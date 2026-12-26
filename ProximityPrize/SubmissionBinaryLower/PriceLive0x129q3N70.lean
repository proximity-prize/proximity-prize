import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
section _FQCerts
set_option linter.all false
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
open ProximityPrize.SubmissionBinaryLower
private noncomputable def _fqr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1600091663 (.sub (.v 0) (.v 1))) (.mul 1136551943 (.v 1))) (.mul (-1591224819) (.v 2))) (.mul 336504563 (.v 3))) (.mul 961450413 (.sub (.v 4) (.v 5)))) (.mul (-1297938975) (.v 6))) (.mul (-258941968) (.sub (.v 7) (.v 5)))) (.mul 45294185 (.v 8))) (.mul 29043655 (.v 9))) (.mul 64509888 (.v 10))) (.mul 100 (.v 11))) (.mul 49324293 (.v 12))) (.mul 7863430 (.v 13))) (.mul 41145201 (.v 14))) (.k 0)
private noncomputable def _fqr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def _fqr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def _fqr3:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def _fqr4:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def _fqr5:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def _fqr6:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def _fqr7:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def _fqr8:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def _fqr9:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def _fqr10:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def _fqr11:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def _fqr12:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def _fqr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def _fqr14:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def _fqr15:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def _fqr16:FQ.R:=.le (.k 64) (.v 11)
private noncomputable def _fqr17:FQ.R:=.le (.mul 0 (.k 64)) (.v 14)
private noncomputable def _fqr18:FQ.R:=.le (.neg (.k 64)) (.v 12)
private noncomputable def _fqr19:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def _fqr20:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def _fqr21:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def _fqr22:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def _fqr23:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 15)
private noncomputable def _fqr24:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 64)
private noncomputable def _fqr25:FQ.R:=.le (.mul (-4) (.k 64)) (.v 13)
private noncomputable def _fqr26:FQ.R:=.le (.mul (-3) (.k 64)) (.v 14)
private noncomputable def _fqr27:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def _fqr28:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def _fqr29:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def _fqr30:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def _fqr31:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def _fqr32:FQ.R:=.le (.v 15) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def _fqr33:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def _fqr34:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 15))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def _fqr35:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul 2 (.v 7)))
private noncomputable def _fqr36:FQ.R:=.le (.add (.sub (.v 0) (.mul 2 (.v 1))) (.k 1)) (.v 2)
private noncomputable def _fqr37:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul 2 (.v 1)))
private noncomputable def _fqr38:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def _fqr39:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 15))
private noncomputable def _fqr40:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def _fqr41:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def _fqr42:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def _fqr43:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 7)))))
private noncomputable def _fqr44:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def _fqr45:FQ.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul 12 (.v 7))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def _fqr46:FQ.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul 20 (.v 7))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def _fqr47:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.v 15) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def _fqr48:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def _fqr49:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.v 15) (.mul 3 (.sub (.k 1) (.v 6)))) (.v 6)) (.mul 4 (.v 7)))))
private noncomputable def _fqr50:FQ.R:=.le (.v 15) (.mul 2 (.v 4))
private noncomputable def _fqr51:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def _fqr52:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 15)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def _fqr53:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def _fqr54:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def _fqr55:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def _fqr56:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.v 15) (.mul 3 (.sub (.k 1) (.v 6)))) (.v 6)) (.mul 4 (.v 7)))))
private noncomputable def _fqr57:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 7)))))
private noncomputable def _fqr58:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def _fqr59:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def _fqr60:FQ.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul 12 (.v 7))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def _fqr61:FQ.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul 20 (.v 7))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def _fqr62:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def _fqr63:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def _fqr64:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def _fqr65:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def _fqr66:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def _fqr67:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def _fqr68:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def _fqr69:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 15)
private noncomputable def _fqr70:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 15)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def _fqr71:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def _fqr72:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def _fqr73:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 4 (.v 10))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 9)
private noncomputable def _fqr74:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def _fqr75:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 64))
private noncomputable def _fqr76:FQ.R:=.le (.mul (-8) (.k 64)) (.v 13)
private noncomputable def _fqr77:FQ.R:=.le (.mul (-6) (.k 64)) (.v 14)
private noncomputable def _fqr78:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def _fqr79:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def _fqr80:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def _fqr81:FQ.R:=.le (.add (.sub (.mul 4 (.v 1)) (.mul 3 (.v 2))) (.v 3)) (.sub (.mul 2 (.v 4)) (.v 5))
private noncomputable def _fqr82:FQ.R:=.le (.sub (.mul 2 (.v 5)) (.mul 2 (.v 2))) (.v 6)
private noncomputable def _fqr83:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def _fqr84:FQ.R:=.le (.mul 3 (.k 64)) (.mul 4 (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def _fqr85:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 4)) (.mul 4 (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul 31 (.v 2))) (.k 1))
private noncomputable def _fqr86:FQ.R:=.le (.mul 3 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr87:FQ.R:=.le (.mul (-12) (.k 64)) (.v 13)
private noncomputable def _fqr88:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def _fqr89:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def _fqr90:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def _fqr91:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def _fqr92:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def _fqr93:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def _fqr94:FQ.R:=.le (.mul (-2) (.k 64)) (.v 14)
private noncomputable def _fqr95:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 64))
private noncomputable def _fqr96:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def _fqr97:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1600091663 (.sub (.v 0) (.v 1))) (.mul 1136551943 (.v 1))) (.mul (-1591224819) (.v 2))) (.mul 336504563 (.v 3))) (.mul 961450413 (.sub (.v 4) (.v 5)))) (.mul (-1297938975) (.v 6))) (.mul (-258941968) (.sub (.v 7) (.v 5)))) (.mul 45294185 (.v 8))) (.mul 1505229988 (.v 6))) (.mul 29043655 (.v 9))) (.mul 64509888 (.v 10))) (.mul (-514933251) (.v 11))) (.mul 100 (.v 12))) (.mul 49324293 (.v 13))) (.mul 7863430 (.v 14))) (.mul 41145201 (.v 15))) (.k 0)
private noncomputable def _fqr98:FQ.R:=.le (.neg (.k 64)) (.v 13)
private noncomputable def _fqr99:FQ.R:=.le (.sub (.v 11) (.k 64)) (.v 8)
private noncomputable def _fqr100:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def _fqr101:FQ.R:=.le (.add (.mul (-12) (.k 64)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def _fqr102:FQ.R:=.le (.sub (.mul 2 (.v 11)) (.v 0)) (.v 4)
private noncomputable def _fqr103:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def _fqr104:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr105:FQ.R:=.le (.mul (-6) (.k 64)) (.v 15)
private noncomputable def _fqr106:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def _fqr107:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 16)
private noncomputable def _fqr108:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def _fqr109:FQ.R:=.le (.add (.mul 2 (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def _fqr110:FQ.R:=.le (.mul (-12) (.k 64)) (.v 14)
private noncomputable def _fqr111:FQ.R:=.le (.mul 2 (.k 64)) (.v 0)
private noncomputable def _fqr112:FQ.R:=.eq (.v 0) (.k 64)
private noncomputable def _fqr113:FQ.R:=.le (.mul 2 (.k 64)) (.v 11)
private noncomputable def _fqr114:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def _fqr115:FQ.R:=.eq (.v 11) (.mul 3 (.k 64))
private noncomputable def _fqr116:FQ.R:=.le (.mul 2 (.v 11)) (.mul 3 (.v 8))
private noncomputable def _fqr117:FQ.R:=.le (.mul 4 (.k 64)) (.v 11)
private noncomputable def _fqr118:FQ.R:=.le (.mul 4 (.k 64)) (.v 8)
private noncomputable def _fqr119:FQ.R:=.le (.mul 2 (.k 64)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def _fqr120:FQ.R:=.le (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 64)
private noncomputable def _fqr121:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def _fqr122:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def _fqr123:FQ.R:=.le (.add (.k 64) (.v 6)) (.v 4)
private noncomputable def _fqr124:FQ.R:=.le (.mul 2 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr125:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 64))) (.v 14)
private noncomputable def _fqr126:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 2 (.k 64))
private noncomputable def _fqr127:FQ.R:=.le (.mul 3 (.k 64)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def _fqr128:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def _fqr129:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def _fqr130:FQ.R:=.le (.mul 5 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr131:FQ.R:=.le (.mul (-4) (.k 64)) (.v 14)
private noncomputable def _fqr132:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr133:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def _fqr134:FQ.R:=.le (.mul (-5) (.k 64)) (.v 14)
private noncomputable def _fqr135:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def _fqr136:FQ.R:=.le (.v 17) (.k 64)
private noncomputable def _fqr137:FQ.R:=.le (.mul (-4) (.k 64)) (.v 15)
private noncomputable def _fqr138:FQ.R:=.le (.v 16) (.k 64)
private noncomputable def _fqr139:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def _fqr140:FQ.R:=.le (.k 64) (.v 0)
private noncomputable def _fqr141:FQ.R:=.le (.mul 4 (.v 0)) (.v 1)
private noncomputable def _fqr142:FQ.R:=.le (.v 1) (.k 64)
private noncomputable def _fqr143:FQ.R:=.le (.mul 2 (.k 64)) (.v 13)
private noncomputable def _fqr144:FQ.R:=.le (.mul 2 (.k 64)) (.v 14)
private noncomputable def _fqr145:FQ.R:=.le (.v 17) (.mul 2 (.k 64))
private noncomputable def _fqr146:FQ.R:=.le (.mul 0 (.k 64)) (.v 15)
private noncomputable def _fqr147:FQ.R:=.le (.v 16) (.mul 2 (.k 64))
private noncomputable def _fqr148:FQ.R:=.le (.v 1) (.mul 2 (.k 64))
private noncomputable def _fqr149:FQ.R:=.le (.mul 9 (.k 64)) (.v 14)
private noncomputable def _fqr150:FQ.R:=.le (.v 17) (.mul 3 (.k 64))
private noncomputable def _fqr151:FQ.R:=.eq (.v 11) (.k 64)
private noncomputable def _fqr152:FQ.R:=.le (.v 16) (.sub (.mul 4 (.v 11)) (.k 64))
private noncomputable def _fqr153:FQ.R:=.le (.v 1) (.mul 3 (.k 64))
private noncomputable def _fqr154:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def _fqr155:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def _fqr156:FQ.R:=.le (.sub (.v 17) (.k 64)) (.v 13)
private noncomputable def _fqr157:FQ.R:=.le (.mul 6 (.k 64)) (.v 15)
private noncomputable def _fqr158:FQ.R:=.le (.mul 4 (.k 64)) (.v 13)
private noncomputable def _fqr159:FQ.R:=.le (.add (.mul (-2) (.k 64)) (.mul 2 (.v 17))) (.v 15)
private noncomputable def _fqr160:FQ.R:=.le (.add (.mul (-3) (.k 64)) (.mul 3 (.v 18))) (.v 14)
private noncomputable def _fqr161:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def _fqr162:FQ.R:=.le (.sub (.v 18) (.k 64)) (.v 13)
private noncomputable def _fqr163:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def _fqr164:FQ.R:=.le (.add (.mul (-2) (.k 64)) (.mul 2 (.v 18))) (.v 15)
private noncomputable def _fqr165:FQ.R:=.le (.add (.mul (-3) (.k 64)) (.mul 3 (.v 17))) (.v 14)
private noncomputable def _fqr166:FQ.R:=.le (.v 18) (.sub (.mul 4 (.v 11)) (.k 64))
private noncomputable def _fqr167:FQ.R:=.le (.sub (.v 16) (.k 64)) (.v 13)
private noncomputable def _fqr168:FQ.R:=.le (.add (.mul (-2) (.k 64)) (.mul 2 (.v 16))) (.v 15)
private noncomputable def _fqr169:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def _fqr170:FQ.R:=.le (.mul 4 (.v 11)) (.v 13)
private noncomputable def _fqr171:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def _fqr172:FQ.R:=.le (.add (.sub (.mul 4 (.v 0)) (.mul 3 (.v 1))) (.v 3)) (.sub (.mul 2 (.v 4)) (.v 5))
private noncomputable def _fqr173:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def _fqr174:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def _fqr175:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 2)) (.v 7))
private noncomputable def _fqr176:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul 0 (.k 64))
private noncomputable def _fqr177:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul 1 (.k 64))
private noncomputable def _fqr178:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def _fqr179:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def _fqr180:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 11)) (.v 16)) (.v 4))
private noncomputable def _fqr181:FQ.R:=.le (.mul (-9) (.k 64)) (.v 14)
private noncomputable def _fqr182:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 64))
private noncomputable def _fqr183:FQ.R:=.le (.v 7) (.k 70)
private noncomputable def _fqr184:FQ.R:=.le (.add (.k 70) (.k 1)) (.v 7)
private noncomputable def _fqr185:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def _fqr186:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def _fqr187:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def _fqr188:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 64))
private noncomputable def _fqr189:FQ.R:=.le (.mul (-2) (.k 64)) (.v 15)
private noncomputable def _fqr190:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul 5 (.k 64))
private noncomputable def _fqr191:FQ.R:=.le (.v 7) (.k 44)
private noncomputable def _fqr192:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 64))
private noncomputable def _fqr193:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 22))
private noncomputable def _fqr194:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 4)
private noncomputable def _fqr195:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def _fqr196:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 11)))) (.add (.mul 3 (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def _fqr197:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def _fqr198:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 64))
private noncomputable def _fqr199:FQ.R:=.le (.mul (-3) (.k 64)) (.v 15)
private noncomputable def _fqr200:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 4 (.v 10))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 9)
private noncomputable def _fqr201:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def _fqr202:FQ.R:=.le (.k 64) (.v 4)
private noncomputable def _fqr203:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 5)) (.mul 2 (.v 4)))) (.add (.mul 3 (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def _fqr204:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul 2 (.k 20))
private noncomputable def _fqr205:FQ.R:=.le (.k 64) (.v 1)
private noncomputable def _fqr206:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 1)) (.v 0)) (.v 3))
private noncomputable def _fqr207:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 3)) (.v 2)) (.v 4)) (.v 0))
private noncomputable def _fqr208:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def _fqr209:FQ.R:=.le (.v 3) (.k 42)
private noncomputable def _fqr210:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 4)) (.v 5)) (.v 6))
private noncomputable def _fqr211:FQ.R:=.eq (.v 4) (.k 64)
private noncomputable def _fqr212:FQ.R:=.eq (.mul 4 (.add (.sub (.v 7) (.v 6)) (.v 3))) (.mul 6 (.k 64))
private noncomputable def _fqr213:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 6)) (.v 3)) (.v 0)) (.v 5))
private noncomputable def _fqr214:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 7)) (.mul 4 (.v 3))) (.v 5)) (.v 0))) (.mul 15 (.v 0))) (.mul 42 (.v 2))) (.k 31)) (.mul 15 (.v 5))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 6)) (.v 3)) (.k 1)) (.v 0)) (.v 5)))) (.mul 2 (.v 8))
private noncomputable def _fqr215:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul 2 (.k 21))
private noncomputable def _fqr216:FQ.R:=.le (.v 8) (.k 158)
private noncomputable def _fqr217:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def _fqr218:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 4)
private noncomputable def _fqr219:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 21))
private noncomputable def _fqr220:FQ.R:=.le (.add (.k 158) (.k 1)) (.v 9)
private noncomputable def _fqr221:FQ.R:=.le (.v 3) (.k 53)
private noncomputable def _fqr222:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 9))
private noncomputable def _fqr223:FQ.R:=.le (.v 9) (.k 185)
private noncomputable def _fqr224:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 3)
private noncomputable def _fqr225:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def _fqr226:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def _fqr227:FQ.R:=.le (.add (.k 185) (.k 1)) (.v 9)
private noncomputable def _fqr228:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def _fqr229:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 1)) (.mul 2 (.v 2)))) (.add (.mul 3 (.sub (.v 3) (.v 4))) (.v 0))
private noncomputable def _fqr230:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 2)) (.v 3)) (.v 1))
private noncomputable def _fqr231:FQ.R:=.eq (.v 2) (.k 64)
private noncomputable def _fqr232:FQ.R:=.eq (.mul 4 (.add (.sub (.v 6) (.v 1)) (.v 5))) (.mul 6 (.k 64))
private noncomputable def _fqr233:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 0)) (.v 7)) (.mul 2 (.v 4)))
private noncomputable def _fqr234:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def _fqr235:FQ.R:=.le (.v 6) (.k 53)
private noncomputable def _fqr236:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def _fqr237:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def _fqr238:FQ.R:=.le (.v 1) (.v 2)
private noncomputable def _fqr239:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 0)) (.v 3)) (.mul 2 (.v 2)))
private noncomputable def _fqr240:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def _fqr241:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def _fqr242:FQ.R:=.le (.v 2) (.sub (.add (.mul 2 (.v 3)) (.v 1)) (.mul 4 (.v 4)))
private noncomputable def _fqr243:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul 3 (.v 0)) (.v 4)) (.mul 2 (.v 1)))
private noncomputable def _fqr244:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def _fqr245:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def _fqr246:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def _fqr247:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def _fqr248:FQ.R:=.le (.mul (-8) (.k 64)) (.v 14)
private noncomputable def _fqr249:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 11)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def _fqr250:FQ.R:=.le (.mul 8 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr251:FQ.R:=.eq (.v 11) (.mul 2 (.k 64))
private noncomputable def _fqr252:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 64))
private noncomputable def _fqr253:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 64))
private noncomputable def _fqr254:FQ.R:=.le (.mul 11 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr255:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 64))
private noncomputable def _fqr256:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 64))
private noncomputable def _fqr257:FQ.R:=.le (.mul 17 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr258:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1590495906 (.sub (.v 0) (.v 1))) (.mul 1139752228 (.v 1))) (.mul (-1594252406) (.v 2))) (.mul 338254307 (.v 3))) (.mul 962192043 (.sub (.v 4) (.v 5)))) (.mul (-1300430350) (.v 6))) (.mul (-245641305) (.sub (.v 7) (.v 5)))) (.mul 27642504 (.v 8))) (.mul 29088953 (.v 9))) (.mul 63060361 (.v 10))) (.mul 100 (.v 11))) (.mul 49213526 (.v 12))) (.mul 1872617 (.v 13))) (.mul 49450554 (.v 14))) (.k 0)
private noncomputable def _fqr259:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1590495906 (.sub (.v 0) (.v 1))) (.mul 1139752228 (.v 1))) (.mul (-1594252406) (.v 2))) (.mul 338254307 (.v 3))) (.mul 962192043 (.sub (.v 4) (.v 5)))) (.mul (-1300430350) (.v 6))) (.mul (-245641305) (.sub (.v 7) (.v 5)))) (.mul 27642504 (.v 8))) (.mul 5000 (.v 6))) (.mul 29088953 (.v 9))) (.mul 63060361 (.v 10))) (.mul (-510404977) (.v 11))) (.mul 100 (.v 12))) (.mul 49213526 (.v 13))) (.mul 1872617 (.v 14))) (.mul 49450554 (.v 15))) (.k 0)
private noncomputable def _fqr260:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def _fqr261:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def _fqr262:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def _fqr263:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def _fqr264:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def _fqr265:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul 2 (.k 0))
private noncomputable def _fqr266:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def _fqr267:FQ.R:=.le (.mul 4 (.v 11)) (.v 18)
private noncomputable def _fqr268:FQ.R:=.le (.mul 4 (.v 11)) (.v 16)
private noncomputable def _fqr269:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 28))
private noncomputable def _fqr270:FQ.R:=.le (.mul 2 (.add (.k 28) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def _fqr271:FQ.R:=.le (.v 9) (.k 158)
private noncomputable def _fqr272:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def _fqr273:FQ.R:=.le (.v 16) (.k 0)
private noncomputable def _fqr274:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 16)
private noncomputable def _fqr275:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 0)) (.mul 2 (.v 1)))) (.add (.mul 3 (.sub (.v 2) (.v 3))) (.v 4))
private noncomputable def _fqr276:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 1)) (.v 2)) (.v 0))
private noncomputable def _fqr277:FQ.R:=.eq (.v 1) (.k 64)
private noncomputable def _fqr278:FQ.R:=.eq (.mul 4 (.add (.sub (.v 6) (.v 0)) (.v 5))) (.mul 6 (.k 64))
private noncomputable def _fqr279:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 7)) (.mul 2 (.v 3)))
private noncomputable def _fqr280:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 0)) (.v 1)) (.mul 2 (.v 2)))
private noncomputable def _fqr281:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def _fqr282:FQ.R:=.le (.v 9) (.k 53)
private noncomputable def _fqr283:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 9)
private noncomputable def _fqr284:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def _fqr285:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 2)
private noncomputable def _fqr286:FQ.R:=.le (.v 3) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def _fqr287:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def _fqr288:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 3)) (.k 1)) (.v 2)) (.v 5)) (.k 0)
@[reducible] private noncomputable def _fqc0:List FQ.C:=[⟨[_fqr29,_fqr30],[1,1]⟩,⟨[_fqr30,_fqr29],[1,1]⟩,⟨[_fqr111,_fqr112],[1,1]⟩]
private theorem _fqk0:FQ.allOk 1 _fqc0=true:=by decide +kernel
@[reducible] private noncomputable def _fqc1:List FQ.C:=[⟨[_fqr140,_fqr141,_fqr142],[4,1,1]⟩,⟨[_fqr140,_fqr141,_fqr148],[4,1,1]⟩,⟨[_fqr140,_fqr141,_fqr153],[4,1,1]⟩,⟨[_fqr201,_fqr264,_fqr265],[1,1,1]⟩]
private theorem _fqk1:FQ.allOk 2 _fqc1=true:=by decide +kernel
@[reducible] private noncomputable def _fqc2:List FQ.C:=[⟨[_fqr36,_fqr37],[1,1]⟩,⟨[_fqr119,_fqr120],[1,1]⟩,⟨[_fqr126,_fqr127],[1,1]⟩,⟨[_fqr127,_fqr126],[1,1]⟩,⟨[_fqr201,_fqr280,_fqr237,_fqr281],[3,1,1,2]⟩]
private theorem _fqk2:FQ.allOk 3 _fqc2=true:=by decide +kernel
@[reducible] private noncomputable def _fqc3:List FQ.C:=[⟨[_fqr201,_fqr238,_fqr239,_fqr240,_fqr241],[3,2,1,1,2]⟩]
private theorem _fqk3:FQ.allOk 4 _fqc3=true:=by decide +kernel
@[reducible] private noncomputable def _fqc4:List FQ.C:=[⟨[_fqr2,_fqr205,_fqr206,_fqr207,_fqr208,_fqr209],[2,2,(-1),1,1,4]⟩]
private theorem _fqk4:FQ.allOk 5 _fqc4=true:=by decide +kernel
@[reducible] private noncomputable def _fqc5:List FQ.C:=[⟨[_fqr201,_fqr78,_fqr79,_fqr80,_fqr202,_fqr203,_fqr204],[5,3,3,3,4,1,6]⟩,⟨[_fqr201,_fqr78,_fqr242,_fqr243,_fqr244,_fqr245],[2,1,1,1,(-3),1]⟩,⟨[_fqr201,_fqr78,_fqr242,_fqr244,_fqr245,_fqr243],[2,1,1,(-3),1,1]⟩,⟨[_fqr285,_fqr286,_fqr287,_fqr245,_fqr288],[1,1,(-5),1,1]⟩]
private theorem _fqk5:FQ.allOk 6 _fqc5=true:=by decide +kernel
@[reducible] private noncomputable def _fqc6:List FQ.C:=[⟨[_fqr2,_fqr78,_fqr79,_fqr80,_fqr81,_fqr82,_fqr83,_fqr84,_fqr85],[1,51,43,2,2,1,4,1,1]⟩,⟨[_fqr2,_fqr171,_fqr20,_fqr80,_fqr172,_fqr173,_fqr174,_fqr175,_fqr176],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[_fqr2,_fqr171,_fqr20,_fqr80,_fqr172,_fqr173,_fqr174,_fqr175,_fqr177],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[_fqr2,_fqr171,_fqr20,_fqr80,_fqr172,_fqr173,_fqr175,_fqr190,_fqr191],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[_fqr201,_fqr229,_fqr230,_fqr231,_fqr232,_fqr233,_fqr234,_fqr235],[14,4,12,8,(-3),6,6,12]⟩,⟨[_fqr275,_fqr276,_fqr277,_fqr278,_fqr279,_fqr234,_fqr240,_fqr235],[12,36,24,(-9),4,4,28,36]⟩]
private theorem _fqk6:FQ.allOk 8 _fqc6=true:=by decide +kernel
@[reducible] private noncomputable def _fqc7:List FQ.C:=[⟨[_fqr201,_fqr78,_fqr79,_fqr210,_fqr211,_fqr212,_fqr213,_fqr214,_fqr215,_fqr216],[20,42,42,25,50,(-10),15,1,5,2]⟩]
private theorem _fqk7:FQ.allOk 9 _fqc7=true:=by decide +kernel
@[reducible] private noncomputable def _fqc8:List FQ.C:=[⟨[_fqr0,_fqr1,_fqr2,_fqr3,_fqr4,_fqr5,_fqr6,_fqr7,_fqr8,_fqr9,_fqr10,_fqr11,_fqr12,_fqr13,_fqr14,_fqr15],[2,90588370,77541692,927063439,16001,200,58087310,129019776,400363759,1004685133,400347758,1190845059,(-672977124),98648586,15726860,82290402]⟩,⟨[_fqr0,_fqr1,_fqr2,_fqr3,_fqr4,_fqr6,_fqr7,_fqr8,_fqr9,_fqr10,_fqr11,_fqr12,_fqr13,_fqr14,_fqr16,_fqr17],[2,90588370,77541692,927063439,16001,58087310,129019776,400363759,1004685133,400347758,1190845059,(-672977124),98648586,15726860,200,82290402]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr2,_fqr3,_fqr5,_fqr6,_fqr22,_fqr88,_fqr89,_fqr33,_fqr90,_fqr91,_fqr92,_fqr93,_fqr94],[12,543530220,591891516,13638431304,5562476640,1200,348523860,774118656,997480480,5884383548,15575267700,1260974824,8430101340,2601267759,94361160,493742412]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr2,_fqr3,_fqr6,_fqr22,_fqr88,_fqr89,_fqr33,_fqr90,_fqr91,_fqr92,_fqr93,_fqr16,_fqr17],[12,543530220,591891516,13638431304,5562476640,348523860,774118656,997480480,5884383548,15575267700,1260974824,8430101340,2601267759,94361160,1200,493742412]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr2,_fqr3,_fqr5,_fqr6,_fqr22,_fqr88,_fqr89,_fqr33,_fqr90,_fqr91,_fqr93,_fqr95,_fqr96],[12,543530220,591891516,13638431304,5562476640,1200,348523860,774118656,997480480,5884383548,15575267700,1260974824,8430101340,94361160,2107525347,493742412]⟩,⟨[_fqr258,_fqr1,_fqr2,_fqr3,_fqr5,_fqr6,_fqr7,_fqr8,_fqr9,_fqr10,_fqr11,_fqr91,_fqr12,_fqr13,_fqr14,_fqr15],[1,27642504,52536469,450743678,100,29088953,63060361,213214591,503304147,213230591,583895612,16000,(-338238307),49213526,1872617,49450554]⟩,⟨[_fqr258,_fqr1,_fqr2,_fqr3,_fqr6,_fqr7,_fqr8,_fqr9,_fqr10,_fqr11,_fqr91,_fqr12,_fqr13,_fqr14,_fqr16,_fqr17],[1,27642504,52536469,450743678,29088953,63060361,213214591,503304147,213230591,583895612,16000,(-338238307),49213526,1872617,100,49450554]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr2,_fqr3,_fqr5,_fqr6,_fqr22,_fqr88,_fqr89,_fqr33,_fqr90,_fqr91,_fqr92,_fqr93,_fqr94],[12,331710048,590562312,13676834736,5408924136,1200,349067436,756724332,1227563456,5857596736,15605164200,1149150608,8598608856,2819161917,22471404,593406648]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr2,_fqr3,_fqr6,_fqr22,_fqr88,_fqr89,_fqr33,_fqr90,_fqr91,_fqr92,_fqr93,_fqr16,_fqr17],[12,331710048,590562312,13676834736,5408924136,349067436,756724332,1227563456,5857596736,15605164200,1149150608,8598608856,2819161917,22471404,1200,593406648]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr2,_fqr3,_fqr5,_fqr6,_fqr22,_fqr88,_fqr89,_fqr33,_fqr90,_fqr91,_fqr93,_fqr95,_fqr96],[12,331710048,590562312,13676834736,5408924136,1200,349067436,756724332,1227563456,5857596736,15605164200,1149150608,8598608856,22471404,2225755269,593406648]⟩]
private theorem _fqk8:FQ.allOk 15 _fqc8=true:=by decide +kernel
@[reducible] private noncomputable def _fqc9:List FQ.C:=[⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr3,_fqr5,_fqr6,_fqr22,_fqr11,_fqr23,_fqr24,_fqr25,_fqr26,_fqr27,_fqr28],[4,181176740,197297172,12645216014,84750315394,58251304622,1854158880,400,116174620,1405016890,16431955024,1405016890,(-3146538343),31453720,164580804,1146977338,1405016890]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr31,_fqr20,_fqr3,_fqr5,_fqr32,_fqr7,_fqr8,_fqr33,_fqr10,_fqr24,_fqr25,_fqr26,_fqr34,_fqr35],[6,271765110,295945758,255349622,166930134,2781238320,600,6186608136,387059328,729812070,4769416308,2472431370,(-2850109391),47180580,246871206,58087310,7057917786]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr20,_fqr38,_fqr3,_fqr5,_fqr22,_fqr33,_fqr11,_fqr24,_fqr25,_fqr26,_fqr27,_fqr39,_fqr40,_fqr41],[8,362353480,394594344,4080700250,6900620579,3708317760,800,2810033780,471286198,9331352502,(-1834755326),62907440,329161608,2293954676,1201348473,116174620,3564443146]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr38,_fqr3,_fqr5,_fqr32,_fqr22,_fqr33,_fqr11,_fqr24,_fqr25,_fqr26,_fqr27,_fqr42],[4,181176740,197297172,5597498996,6225268644,486541380,1854158880,400,580873100,1405016890,2017864672,5867024724,(-917377663),31453720,164580804,1146977338,58087310]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr38,_fqr3,_fqr5,_fqr32,_fqr22,_fqr11,_fqr24,_fqr25,_fqr26,_fqr27,_fqr43],[4,181176740,197297172,94395724,2740030044,2017864672,1648287580,1854158880,400,580873100,1405016890,3543532324,(-917377663),31453720,164580804,1146977338,58087310]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr38,_fqr3,_fqr5,_fqr22,_fqr11,_fqr24,_fqr25,_fqr26,_fqr27,_fqr39,_fqr44],[4,181176740,197297172,1837015024,3901776244,2017864672,776977930,1854158880,400,1405016890,4124405424,(-917377663),31453720,164580804,1146977338,871309650,58087310]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr38,_fqr3,_fqr5,_fqr32,_fqr22,_fqr11,_fqr24,_fqr25,_fqr26,_fqr27,_fqr45],[12,543530220,591891516,864060272,8220090132,6053594016,4944862740,5562476640,1200,1161746200,4215050670,10630596972,(-2752132989),94361160,493742412,3440932014,29043655]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr38,_fqr3,_fqr5,_fqr32,_fqr22,_fqr11,_fqr24,_fqr25,_fqr26,_fqr27,_fqr46],[24,1087060440,1183783032,4051612944,21087165064,12107188032,9889725480,11124953280,2400,1161746200,8430101340,23584686344,(-5504265978),188722320,987484824,6881864028,29043655]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr2,_fqr38,_fqr3,_fqr5,_fqr7,_fqr8,_fqr10,_fqr11,_fqr24,_fqr25,_fqr26,_fqr47,_fqr48,_fqr41],[4,181176740,197297172,886500828,4332862666,1854158880,400,258039552,1114785648,1962409714,1220039924,(-917377663),31453720,164580804,58087310,1718869712,1742619300]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr38,_fqr3,_fqr5,_fqr32,_fqr22,_fqr11,_fqr24,_fqr25,_fqr26,_fqr27,_fqr42],[4,181176740,197297172,3579634324,6225268644,2017864672,486541380,1854158880,400,580873100,1405016890,5867024724,(-917377663),31453720,164580804,1146977338,58087310]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr21,_fqr38,_fqr3,_fqr5,_fqr32,_fqr22,_fqr11,_fqr24,_fqr25,_fqr26,_fqr27,_fqr48,_fqr49,_fqr43],[100,4529418500,4932429300,36746466580,54907339720,46353972000,10000,28221977720,35125422250,61188007660,(-22934441575),786343000,4114520100,28674433450,25040407340,685007511,767175239]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr20,_fqr21,_fqr38,_fqr3,_fqr5,_fqr22,_fqr11,_fqr24,_fqr25,_fqr26,_fqr27,_fqr47,_fqr48,_fqr44],[4,181176740,197297172,2159156944,1436991572,2229160680,1854158880,400,1405016890,3543532324,(-917377663),31453720,164580804,1146977338,29043655,50822551,29043655]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr31,_fqr2,_fqr20,_fqr3,_fqr5,_fqr7,_fqr8,_fqr10,_fqr11,_fqr24,_fqr25,_fqr26,_fqr47,_fqr50],[4,181176740,197297172,871245646,886500828,1695248132,1854158880,400,258039552,2810033780,2810033780,1220039924,(-917377663),31453720,164580804,58087310,1742619300]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr20,_fqr21,_fqr38,_fqr3,_fqr5,_fqr22,_fqr33,_fqr11,_fqr24,_fqr25,_fqr26,_fqr27,_fqr39,_fqr51],[4,181176740,197297172,3901776244,1240950746,776977930,1854158880,400,1405016890,776913926,4124405424,(-917377663),31453720,164580804,1146977338,871309650,58087310]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr38,_fqr3,_fqr5,_fqr22,_fqr11,_fqr24,_fqr25,_fqr26,_fqr27,_fqr52,_fqr53,_fqr41],[80,3623534800,3945943440,12316784135,5113542980,90445414480,37083177600,8000,28100337800,74230747320,(-18347553260),629074400,3291616080,22939546760,359247893,802498307,36764814510]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr38,_fqr3,_fqr5,_fqr22,_fqr11,_fqr24,_fqr25,_fqr26,_fqr27,_fqr52,_fqr44],[44,1992944140,2170268892,10622759114,37691680784,20453892092,18131163380,20395747680,4400,15455185790,43625840364,(-10091154293),345990920,1810388844,12616750718,174261930,464698480]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr38,_fqr3,_fqr5,_fqr54,_fqr22,_fqr11,_fqr24,_fqr25,_fqr26,_fqr27,_fqr55,_fqr56,_fqr57,_fqr41],[40,1811767400,1972971720,36229252900,18541588800,4000,13425958480,14050168900,21065407520,(-9173776630),314537200,1645808040,11469773380,21518177720,359247893,221625207,12993688860]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr38,_fqr3,_fqr5,_fqr32,_fqr22,_fqr33,_fqr11,_fqr24,_fqr25,_fqr26,_fqr27,_fqr55,_fqr49,_fqr43],[60,2717651100,2959457580,35285615680,27812383200,6000,19274398480,21075253350,19706668100,32030380900,(-13760664945),471805800,2468712060,17204660070,11706059240,528065099,343244551]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr38,_fqr3,_fqr5,_fqr22,_fqr33,_fqr11,_fqr58,_fqr24,_fqr25,_fqr26,_fqr27,_fqr52,_fqr55,_fqr44],[44,1992944140,2170268892,18131163380,20395747680,4400,15455185790,20453892092,12549189158,31076651206,(-10091154293),345990920,1810388844,12616750718,174261930,24461621628,464698480]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr38,_fqr3,_fqr5,_fqr32,_fqr22,_fqr33,_fqr11,_fqr58,_fqr24,_fqr25,_fqr26,_fqr27,_fqr55,_fqr45],[12,543530220,591891516,4944862740,5562476640,1200,1161746200,4215050670,6053594016,3712942684,6917654288,(-2752132989),94361160,493742412,3440932014,5615218444,29043655]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr38,_fqr3,_fqr5,_fqr32,_fqr22,_fqr33,_fqr11,_fqr58,_fqr24,_fqr25,_fqr26,_fqr27,_fqr55,_fqr46],[24,1087060440,1183783032,9889725480,11124953280,2400,1161746200,8430101340,12107188032,7425885368,16158800976,(-5504265978),188722320,987484824,6881864028,11230436888,29043655]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr38,_fqr3,_fqr5,_fqr22,_fqr33,_fqr11,_fqr58,_fqr24,_fqr25,_fqr26,_fqr27,_fqr52,_fqr55,_fqr59],[44,1992944140,2170268892,18131163380,20395747680,4400,15455185790,20453892092,12549189158,31076651206,(-10091154293),345990920,1810388844,12616750718,174261930,24461621628,464698480]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr38,_fqr3,_fqr5,_fqr54,_fqr22,_fqr11,_fqr24,_fqr25,_fqr26,_fqr27,_fqr52,_fqr55,_fqr60,_fqr41],[500,22647092500,24662146500,432611058640,231769860000,50000,228972578700,175627111250,247267627860,(-114672207875),3931715000,20572600500,143372167250,2445923908,301077153780,802498307,227773844920]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr38,_fqr3,_fqr5,_fqr32,_fqr22,_fqr33,_fqr11,_fqr58,_fqr24,_fqr25,_fqr26,_fqr27,_fqr55,_fqr43],[4,181176740,197297172,1648287580,1854158880,400,580873100,1405016890,2017864672,1431271928,2112260396,(-917377663),31453720,164580804,1146977338,1484490748,58087310]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr38,_fqr3,_fqr5,_fqr54,_fqr22,_fqr11,_fqr24,_fqr25,_fqr26,_fqr27,_fqr52,_fqr55,_fqr61,_fqr41],[80,3623534800,3945943440,70353613140,37083177600,8000,34907154700,28100337800,42130815040,(-18347553260),629074400,3291616080,22939546760,420978532,43036355440,61730639,36147508120]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr2,_fqr3,_fqr5,_fqr7,_fqr25,_fqr24,_fqr26,_fqr52,_fqr62,_fqr63,_fqr64,_fqr65,_fqr66,_fqr67],[4,181176740,197297172,2106540752,1854158880,400,258039552,31453720,(-917377663),164580804,58087310,1103452476,6364899276,4646984800,2810033780,4901319350,9838804704]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr2,_fqr38,_fqr3,_fqr5,_fqr32,_fqr7,_fqr8,_fqr10,_fqr24,_fqr25,_fqr26,_fqr68,_fqr53],[4,181176740,197297172,1475932338,3849160052,2590243366,1854158880,400,580873100,258039552,4716611696,3763322738,(-917377663),31453720,164580804,5867024724,58087310]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr2,_fqr20,_fqr38,_fqr3,_fqr5,_fqr32,_fqr7,_fqr8,_fqr10,_fqr24,_fqr25,_fqr26,_fqr68,_fqr57],[4,181176740,197297172,1525667652,533373924,1742683304,1854158880,400,580873100,258039552,4088239420,3449136600,(-917377663),31453720,164580804,3543532324,58087310]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr2,_fqr38,_fqr3,_fqr5,_fqr7,_fqr8,_fqr69,_fqr10,_fqr24,_fqr25,_fqr26,_fqr68,_fqr59],[4,181176740,197297172,23749588,2106540752,1718933716,1854158880,400,258039552,7040104096,1742619300,2311139988,(-917377663),31453720,164580804,5867024724,58087310]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr2,_fqr20,_fqr38,_fqr3,_fqr5,_fqr32,_fqr7,_fqr8,_fqr10,_fqr24,_fqr25,_fqr26,_fqr68,_fqr60],[12,543530220,591891516,4577002956,438375572,5808923012,5562476640,1200,1161746200,774118656,11102972060,9766536700,(-2752132989),94361160,493742412,10630596972,29043655]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr38,_fqr3,_fqr5,_fqr32,_fqr7,_fqr8,_fqr9,_fqr10,_fqr24,_fqr25,_fqr26,_fqr68,_fqr61],[24,1087060440,1183783032,11039122740,2902215684,11124953280,2400,1161746200,1548237312,32806691288,11477498312,19094697828,(-5504265978),188722320,987484824,23584686344,29043655]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr38,_fqr3,_fqr5,_fqr22,_fqr10,_fqr11,_fqr24,_fqr25,_fqr26,_fqr27,_fqr70,_fqr53,_fqr41],[60,2717651100,2959457580,2380350955,74242238140,27812383200,6000,20298472770,776780580,52080581560,(-13760664945),471805800,2468712060,16427879490,359247893,512061757,30267970080]⟩]
private theorem _fqk9:FQ.allOk 16 _fqc9=true:=by decide +kernel
@[reducible] private noncomputable def _fqc10:List FQ.C:=[⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr38,_fqr3,_fqr5,_fqr32,_fqr22,_fqr33,_fqr11,_fqr24,_fqr25,_fqr26,_fqr27,_fqr43],[4,181176740,197297172,2112260396,2740030044,1648287580,1854158880,400,580873100,1405016890,2017864672,3543532324,(-917377663),31453720,164580804,1146977338,58087310]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr38,_fqr3,_fqr5,_fqr22,_fqr33,_fqr11,_fqr24,_fqr25,_fqr26,_fqr27,_fqr70,_fqr44],[4,181176740,197297172,3070701011,3901776244,1648287580,1854158880,400,1405016890,2017864672,4124405424,(-917377663),31453720,164580804,1146977338,17426193,40661117]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr38,_fqr3,_fqr5,_fqr32,_fqr22,_fqr33,_fqr11,_fqr24,_fqr25,_fqr26,_fqr27,_fqr45],[12,543530220,591891516,6917654288,8220090132,4944862740,5562476640,1200,1161746200,4215050670,6053594016,10630596972,(-2752132989),94361160,493742412,3440932014,29043655]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr38,_fqr3,_fqr5,_fqr32,_fqr22,_fqr33,_fqr11,_fqr24,_fqr25,_fqr26,_fqr27,_fqr46],[24,1087060440,1183783032,16158800976,21087165064,9889725480,11124953280,2400,1161746200,8430101340,12107188032,23584686344,(-5504265978),188722320,987484824,6881864028,29043655]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr38,_fqr3,_fqr5,_fqr54,_fqr22,_fqr10,_fqr11,_fqr24,_fqr25,_fqr26,_fqr27,_fqr70,_fqr57,_fqr41],[60,2717651100,2959457580,56140118815,27812383200,6000,12981501755,4936620060,16138633290,31598111280,(-13760664945),471805800,2468712060,1066026780,359247893,512061757,30267970080]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr20,_fqr21,_fqr38,_fqr3,_fqr5,_fqr32,_fqr22,_fqr11,_fqr58,_fqr24,_fqr25,_fqr26,_fqr27,_fqr43],[4,181176740,197297172,2551238596,2017864672,1648287580,1854158880,400,580873100,1405016890,3449136600,94395724,(-917377663),31453720,164580804,1146977338,58087310]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr20,_fqr21,_fqr38,_fqr3,_fqr5,_fqr22,_fqr11,_fqr58,_fqr24,_fqr25,_fqr26,_fqr27,_fqr70,_fqr44],[4,181176740,197297172,1796103566,2017864672,1648287580,1854158880,400,1405016890,3071569085,1052836339,(-917377663),31453720,164580804,1146977338,17426193,40661117]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr20,_fqr21,_fqr38,_fqr3,_fqr5,_fqr32,_fqr22,_fqr11,_fqr58,_fqr24,_fqr25,_fqr26,_fqr27,_fqr45],[12,543530220,591891516,6491969588,6053594016,4944862740,5562476640,1200,1161746200,4215050670,9766536700,864060272,(-2752132989),94361160,493742412,3440932014,29043655]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr20,_fqr21,_fqr38,_fqr3,_fqr5,_fqr22,_fqr11,_fqr58,_fqr24,_fqr25,_fqr26,_fqr27,_fqr70,_fqr59],[4,181176740,197297172,1796103566,2017864672,1648287580,1854158880,400,1405016890,3071569085,1052836339,(-917377663),31453720,164580804,1146977338,17426193,40661117]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr38,_fqr3,_fqr5,_fqr7,_fqr54,_fqr22,_fqr10,_fqr11,_fqr24,_fqr25,_fqr26,_fqr70,_fqr60,_fqr41],[380,17211790300,18743231340,351286904520,176145093600,38000,3489732200,76242123950,21024025240,112452579310,189880136300,(-87150877985),2988103400,15635176380,2445923908,512061757,191697143840]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr38,_fqr3,_fqr5,_fqr54,_fqr22,_fqr10,_fqr11,_fqr24,_fqr25,_fqr26,_fqr27,_fqr70,_fqr61,_fqr41],[800,36235348000,39459434400,751948662580,370831776000,80000,169672945020,65821600800,215181777200,421308150400,(-183475532600),6290744000,32916160800,14213690400,5472720916,512061757,403572934400]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr20,_fqr21,_fqr38,_fqr3,_fqr5,_fqr32,_fqr22,_fqr11,_fqr24,_fqr25,_fqr26,_fqr27,_fqr49,_fqr43],[40,1811767400,1972971720,25040407340,19706668100,16954854420,18541588800,4000,6280709620,14050168900,34491366000,(-9173776630),314537200,1645808040,11469773380,23598931,557274169]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr38,_fqr71,_fqr3,_fqr5,_fqr72,_fqr10,_fqr11,_fqr24,_fqr25,_fqr26,_fqr73],[4,181176740,197297172,3137281910,10376028484,831280484,230709642,374214172,1854158880,400,51664732,1082467450,6872356188,(-1084932907),31453720,164580804,64509888]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr38,_fqr71,_fqr3,_fqr72,_fqr74,_fqr33,_fqr10,_fqr11,_fqr24,_fqr25,_fqr16,_fqr17],[4,181176740,197297172,4151340410,8397725252,359729418,83919676,1854158880,83919676,10751648,3755728740,1469526778,4033921116,(-611860395),31453720,400,164580804]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr20,_fqr21,_fqr3,_fqr5,_fqr32,_fqr22,_fqr74,_fqr33,_fqr10,_fqr75,_fqr76,_fqr27,_fqr77,_fqr35],[6,271765110,295945758,1154414404,2184317398,2781238320,600,7057917786,1726237125,58087310,7057821780,729812070,(-2850109391),47180580,2733273237,246871206,7057917786]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr38,_fqr3,_fqr5,_fqr32,_fqr22,_fqr11,_fqr75,_fqr76,_fqr27,_fqr77,_fqr40],[4,181176740,197297172,965705374,6225268644,2017864672,486541380,1854158880,400,580873100,1405016890,5867024724,(-917377663),31453720,1146977338,164580804,58087310]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr31,_fqr20,_fqr3,_fqr5,_fqr32,_fqr7,_fqr8,_fqr33,_fqr10,_fqr11,_fqr75,_fqr76,_fqr77,_fqr47],[4,181176740,197297172,15127174,2551366604,1854158880,400,1742619300,258039552,2810033780,856118472,2810033780,1220039924,(-917377663),31453720,164580804,58087310]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr20,_fqr21,_fqr38,_fqr3,_fqr5,_fqr22,_fqr33,_fqr11,_fqr75,_fqr76,_fqr27,_fqr77,_fqr39,_fqr51],[4,181176740,197297172,3901776244,1240950746,776977930,1854158880,400,1405016890,776913926,4124405424,(-917377663),31453720,1146977338,164580804,871309650,58087310]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr31,_fqr2,_fqr3,_fqr5,_fqr32,_fqr7,_fqr22,_fqr74,_fqr33,_fqr10,_fqr75,_fqr76,_fqr77,_fqr52],[100,4529418500,4932429300,479744565,29380971348,46353972000,10000,94105570480,1498231290,538947606,183908746,87742627660,35689927120,(-22014897845),786343000,4114520100,1176319631]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr31,_fqr2,_fqr3,_fqr5,_fqr32,_fqr7,_fqr8,_fqr33,_fqr10,_fqr11,_fqr75,_fqr76,_fqr77,_fqr70],[4,181176740,197297172,243001378,933871996,1854158880,400,4066111700,258039552,486541380,2951736668,1648287580,58293724,(-917377663),31453720,164580804,58087310]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr38,_fqr71,_fqr3,_fqr5,_fqr72,_fqr10,_fqr11,_fqr75,_fqr76,_fqr73,_fqr77],[4,181176740,197297172,3137281910,10376028484,831280484,230709642,374214172,1854158880,400,51664732,1082467450,6872356188,(-1084932907),31453720,64509888,164580804]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr20,_fqr38,_fqr3,_fqr5,_fqr72,_fqr33,_fqr10,_fqr11,_fqr23,_fqr58,_fqr86,_fqr87,_fqr73,_fqr77],[4,181176740,197297172,2438903696,979137986,1854158880,400,51664732,831280484,1082467450,2903793794,374214172,3220134050,1084932907,31453720,64509888,164580804]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr3,_fqr5,_fqr7,_fqr22,_fqr69,_fqr33,_fqr10,_fqr11,_fqr86,_fqr87,_fqr34,_fqr77],[12,543530220,591891516,11862517028,25080292812,5562476640,1200,632621076,141497580,1742619300,11281451916,1459624140,14115835572,2171259889,94361160,116174620,493742412]⟩,⟨[_fqr97,_fqr98,_fqr2,_fqr21,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr88,_fqr89,_fqr99,_fqr16,_fqr100,_fqr101,_fqr102,_fqr103],[1,49324293,1322759844,1276871864,463539716,4,100,29043655,64509888,107061926,595446519,45294185,935377832,207291013,7863430,702508449,41145201]⟩,⟨[_fqr97,_fqr98,_fqr31,_fqr2,_fqr3,_fqr4,_fqr13,_fqr6,_fqr22,_fqr88,_fqr99,_fqr16,_fqr100,_fqr101,_fqr102,_fqr104,_fqr105],[4,197297172,66065716,249617636,1060230172,793928708,400,116174620,258039552,2293954676,181176740,5329368712,895229768,31453720,3603962488,33901369,164580804]⟩,⟨[_fqr97,_fqr98,_fqr31,_fqr2,_fqr3,_fqr4,_fqr13,_fqr6,_fqr22,_fqr88,_fqr99,_fqr16,_fqr100,_fqr24,_fqr110,_fqr105,_fqr102],[4,197297172,66065716,249617636,1060230172,793928708,400,116174620,258039552,2293954676,181176740,5329368712,895229768,60459791,31453720,164580804,3603962488]⟩,⟨[_fqr97,_fqr98,_fqr2,_fqr21,_fqr3,_fqr4,_fqr13,_fqr6,_fqr22,_fqr88,_fqr100,_fqr24,_fqr110,_fqr113,_fqr102,_fqr114,_fqr105],[4,197297172,249617636,66065716,1060230172,793928708,400,116174620,258039552,2293954676,829164052,60459791,31453720,5329368712,3603962488,(-181176740),164580804]⟩,⟨[_fqr97,_fqr98,_fqr2,_fqr21,_fqr3,_fqr4,_fqr13,_fqr6,_fqr22,_fqr88,_fqr100,_fqr24,_fqr110,_fqr102,_fqr115,_fqr116,_fqr105],[12,591891516,748852908,198197148,3180690516,2381786124,1200,348523860,774118656,6881864028,2487492156,181379373,94361160,10811887464,(-15806929396),181176740,493742412]⟩,⟨[_fqr97,_fqr98,_fqr31,_fqr2,_fqr3,_fqr4,_fqr13,_fqr6,_fqr22,_fqr88,_fqr100,_fqr24,_fqr110,_fqr102,_fqr117,_fqr118,_fqr105],[4,197297172,66065716,249617636,1060230172,793928708,400,116174620,258039552,2293954676,895229768,60459791,31453720,3603962488,5148191972,181176740,164580804]⟩,⟨[_fqr97,_fqr2,_fqr3,_fqr13,_fqr6,_fqr22,_fqr88,_fqr99,_fqr16,_fqr100,_fqr121,_fqr122,_fqr123,_fqr124,_fqr125,_fqr14,_fqr105],[8,8898053310,2517424698,800,232349240,516079104,4587909352,362353480,2524752308,3378316952,1190893062,6281864836,529095786,266284915,62907440,394594344,329161608]⟩,⟨[_fqr97,_fqr1,_fqr19,_fqr2,_fqr38,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr154,_fqr133,_fqr155,_fqr151,_fqr158,_fqr149,_fqr157],[2,90588370,414582026,716206942,302176688,590574877,336504563,200,58087310,129019776,702508445,60459791,797296111,1029866502,98648586,15726860,82290402]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr3,_fqr5,_fqr6,_fqr22,_fqr11,_fqr23,_fqr24,_fqr25,_fqr26,_fqr27,_fqr28],[4,110570016,196854104,12897977284,86356121796,59399937004,1802974712,400,116355812,1433101476,16666597208,1433101476,(-3204457259),7490468,197802216,1180860032,1433101476]⟩]
private theorem _fqk10:FQ.allOk 16 _fqc10=true:=by decide +kernel
@[reducible] private noncomputable def _fqc11:List FQ.C:=[⟨[_fqr258,_fqr1,_fqr18,_fqr31,_fqr20,_fqr3,_fqr5,_fqr32,_fqr7,_fqr8,_fqr33,_fqr10,_fqr24,_fqr25,_fqr26,_fqr34,_fqr35],[12,331710048,590562312,528627980,471662784,5408924136,1200,12242758884,756724332,1617260136,9386822664,5107934496,(-5675345057),22471404,593406648,116355812,13988096064]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr20,_fqr38,_fqr3,_fqr5,_fqr22,_fqr33,_fqr11,_fqr24,_fqr25,_fqr26,_fqr27,_fqr39,_fqr40,_fqr41],[8,221140032,393708208,4094013222,6853832633,3605949424,800,2866202952,468178770,9353484970,(-1840066734),14980936,395604432,2361720064,1149514323,116355812,3462586766]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr19,_fqr20,_fqr38,_fqr3,_fqr5,_fqr32,_fqr22,_fqr33,_fqr11,_fqr24,_fqr25,_fqr26,_fqr27,_fqr42],[4,110570016,196854104,5498813476,6077328640,539086712,1802974712,400,581779060,1433101476,1965382768,5826256808,(-920033367),7490468,197802216,1180860032,58177906]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr38,_fqr3,_fqr5,_fqr32,_fqr22,_fqr11,_fqr24,_fqr25,_fqr26,_fqr27,_fqr43],[4,110570016,196854104,42756348,2586654280,1965382768,1702644832,1802974712,400,581779060,1433101476,3499140568,(-920033367),7490468,197802216,1180860032,58177906]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr38,_fqr3,_fqr5,_fqr22,_fqr11,_fqr24,_fqr25,_fqr26,_fqr27,_fqr39,_fqr44],[4,110570016,196854104,1788093528,3750212400,1965382768,829976242,1802974712,400,1433101476,4080919628,(-920033367),7490468,197802216,1180860032,872668590,58177906]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr38,_fqr3,_fqr5,_fqr32,_fqr22,_fqr11,_fqr24,_fqr25,_fqr26,_fqr27,_fqr45],[12,331710048,590562312,710048104,7759962840,5896148304,5107934496,5408924136,1200,1163558120,4299304428,10497421704,(-2760100101),22471404,593406648,3542580096,29088953]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr38,_fqr3,_fqr5,_fqr32,_fqr22,_fqr11,_fqr24,_fqr25,_fqr26,_fqr27,_fqr46],[24,663420096,1181124624,3747212448,20174158160,11792296608,10215868992,10817848272,2400,1163558120,8598608856,23321959648,(-5520200202),44942808,1186813296,7085160192,29088953]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr2,_fqr38,_fqr3,_fqr5,_fqr7,_fqr8,_fqr10,_fqr11,_fqr24,_fqr25,_fqr26,_fqr47,_fqr48,_fqr41],[4,110570016,196854104,943512532,4340396828,1802974712,400,252241444,1166758016,2016480484,1172024328,(-920033367),7490468,197802216,58177906,1722327058,1745337180]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr38,_fqr3,_fqr5,_fqr32,_fqr22,_fqr11,_fqr24,_fqr25,_fqr26,_fqr27,_fqr42],[4,110570016,196854104,3533430708,6077328640,1965382768,539086712,1802974712,400,581779060,1433101476,5826256808,(-920033367),7490468,197802216,1180860032,58177906]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr21,_fqr38,_fqr3,_fqr5,_fqr32,_fqr22,_fqr11,_fqr24,_fqr25,_fqr26,_fqr27,_fqr48,_fqr49,_fqr43],[20,552850080,984270520,7240259560,11099878440,9014873560,2000,5495549580,7165507380,12322394280,(-4600166835),37452340,989011080,5904300160,4959526820,129332714,161556816]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr20,_fqr21,_fqr38,_fqr3,_fqr5,_fqr22,_fqr11,_fqr24,_fqr25,_fqr26,_fqr27,_fqr47,_fqr48,_fqr44],[4,110570016,196854104,2004875220,1383603708,2284423892,1802974712,400,1433101476,3499140568,(-920033367),7490468,197802216,1180860032,29088953,102688417,29088953]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr31,_fqr2,_fqr20,_fqr3,_fqr5,_fqr7,_fqr8,_fqr10,_fqr11,_fqr24,_fqr25,_fqr26,_fqr47,_fqr50],[4,110570016,196854104,872604590,943512532,1699444936,1802974712,400,252241444,2866202952,2866202952,1172024328,(-920033367),7490468,197802216,58177906,1745337180]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr20,_fqr21,_fqr38,_fqr3,_fqr5,_fqr22,_fqr33,_fqr11,_fqr24,_fqr25,_fqr26,_fqr27,_fqr39,_fqr51],[4,110570016,196854104,3750212400,1135470526,829976242,1802974712,400,1433101476,829912242,4080919628,(-920033367),7490468,197802216,1180860032,872668590,58177906]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr19,_fqr20,_fqr38,_fqr3,_fqr5,_fqr22,_fqr11,_fqr24,_fqr25,_fqr26,_fqr27,_fqr52,_fqr53,_fqr41],[80,2211400320,3937082080,13594961205,6140713500,89397044960,36059494240,8000,28662029520,75017024920,(-18400667340),149809360,3956044320,23617200640,345900927,817657193,35848646090]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr38,_fqr3,_fqr5,_fqr22,_fqr11,_fqr24,_fqr25,_fqr26,_fqr27,_fqr52,_fqr44],[44,1216270176,2165395144,10069674318,36016324860,19873873268,18729093152,19832721832,4400,15764116236,43144778728,(-10120367037),82395148,2175824376,12989460352,174533718,465423248]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr38,_fqr3,_fqr5,_fqr54,_fqr22,_fqr11,_fqr24,_fqr25,_fqr26,_fqr27,_fqr55,_fqr56,_fqr57,_fqr41],[40,1105700160,1968541040,36007611540,18029747120,4000,13408473600,14331014760,21155368600,(-9200333670),74904680,1978022160,11808600320,21459359040,345900927,235878133,12735809140]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr38,_fqr3,_fqr5,_fqr32,_fqr22,_fqr33,_fqr11,_fqr24,_fqr25,_fqr26,_fqr27,_fqr55,_fqr49,_fqr43],[60,1658550240,2952811560,35580368060,27044620680,6000,18767381480,21496522140,19440045940,32405717360,(-13800500505),112357020,2967033240,17712900480,11403663700,502034779,370633811]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr38,_fqr3,_fqr5,_fqr22,_fqr33,_fqr11,_fqr58,_fqr24,_fqr25,_fqr26,_fqr27,_fqr52,_fqr55,_fqr44],[44,1216270176,2165395144,18729093152,19832721832,4400,15764116236,19873873268,13201231142,29943547586,(-10120367037),82395148,2175824376,12989460352,174533718,23870770312,465423248]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr38,_fqr3,_fqr5,_fqr32,_fqr22,_fqr33,_fqr11,_fqr58,_fqr24,_fqr25,_fqr26,_fqr27,_fqr55,_fqr45],[12,331710048,590562312,5107934496,5408924136,1200,1163558120,4299304428,5896148304,3891225296,6606196408,(-2760100101),22471404,593406648,3542580096,5452429976,29088953]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr38,_fqr3,_fqr5,_fqr32,_fqr22,_fqr33,_fqr11,_fqr58,_fqr24,_fqr25,_fqr26,_fqr27,_fqr55,_fqr46],[24,663420096,1181124624,10215868992,10817848272,2400,1163558120,8598608856,11792296608,7782450592,15539509056,(-5520200202),44942808,1186813296,7085160192,10904859952,29088953]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr38,_fqr3,_fqr5,_fqr22,_fqr33,_fqr11,_fqr58,_fqr24,_fqr25,_fqr26,_fqr27,_fqr52,_fqr55,_fqr59],[44,1216270176,2165395144,18729093152,19832721832,4400,15764116236,19873873268,13201231142,29943547586,(-10120367037),82395148,2175824376,12989460352,174533718,23870770312,465423248]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr38,_fqr3,_fqr5,_fqr54,_fqr22,_fqr11,_fqr24,_fqr25,_fqr26,_fqr27,_fqr52,_fqr55,_fqr60,_fqr41],[500,13821252000,24606763000,430087096860,225371839000,50000,226763297300,179137684500,248088963640,(-115004170875),936308500,24725277000,147607504000,2366295092,300948275720,817657193,222009895080]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr38,_fqr3,_fqr5,_fqr32,_fqr22,_fqr33,_fqr11,_fqr58,_fqr24,_fqr25,_fqr26,_fqr27,_fqr55,_fqr43],[4,110570016,196854104,1702644832,1802974712,400,581779060,1433101476,1965382768,1491001452,2008139116,(-920033367),7490468,197802216,1180860032,1429623952,58177906]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr38,_fqr3,_fqr5,_fqr54,_fqr22,_fqr11,_fqr24,_fqr25,_fqr26,_fqr27,_fqr52,_fqr55,_fqr61,_fqr41],[1040,28748204160,51182067040,909626053820,468773425120,104000,448773256980,372606383760,550039583600,(-239208675420),1947521680,51428576160,307023608320,5314369244,557943335040,817657193,457855827240]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr2,_fqr3,_fqr5,_fqr7,_fqr25,_fqr24,_fqr26,_fqr52,_fqr62,_fqr63,_fqr64,_fqr65,_fqr66,_fqr67],[4,110570016,196854104,2115536860,1802974712,400,252241444,7490468,(-920033367),197802216,58177906,1155091912,6377009624,4654232480,2866202952,4910831870,9856017880]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr19,_fqr2,_fqr38,_fqr3,_fqr5,_fqr32,_fqr7,_fqr8,_fqr10,_fqr24,_fqr25,_fqr26,_fqr68,_fqr53],[4,110570016,196854104,1477457772,3860874040,2595059648,1802974712,400,581779060,252241444,4674364792,3770283872,(-920033367),7490468,197802216,5826256808,58177906]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr2,_fqr20,_fqr38,_fqr3,_fqr5,_fqr32,_fqr7,_fqr8,_fqr10,_fqr24,_fqr25,_fqr26,_fqr68,_fqr57],[4,110570016,196854104,1533757800,535758816,1745401180,1802974712,400,581779060,252241444,4046565488,3456384220,(-920033367),7490468,197802216,3499140568,58177906]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr19,_fqr2,_fqr38,_fqr3,_fqr5,_fqr7,_fqr8,_fqr69,_fqr10,_fqr24,_fqr25,_fqr26,_fqr68,_fqr59],[4,110570016,196854104,23010122,2115536860,1722391058,1802974712,400,252241444,7001481032,1745337180,2315836222,(-920033367),7490468,197802216,5826256808,58177906]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr2,_fqr20,_fqr38,_fqr3,_fqr5,_fqr32,_fqr7,_fqr8,_fqr10,_fqr24,_fqr25,_fqr26,_fqr68,_fqr60],[12,331710048,590562312,4601273400,443718328,5817982600,5408924136,1200,1163558120,756724332,10976138344,9787373600,(-2760100101),22471404,593406648,10497421704,29088953]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr19,_fqr38,_fqr3,_fqr5,_fqr32,_fqr7,_fqr8,_fqr9,_fqr10,_fqr24,_fqr25,_fqr26,_fqr68,_fqr61],[24,663420096,1181124624,11085944712,2877136728,10817848272,2400,1163558120,1513448664,32594503072,11529663040,19131028872,(-5520200202),44942808,1186813296,23321959648,29088953]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr19,_fqr38,_fqr3,_fqr5,_fqr22,_fqr10,_fqr11,_fqr24,_fqr25,_fqr26,_fqr27,_fqr70,_fqr53,_fqr41],[20,552850080,984270520,1045771865,24558104290,9014873560,2000,7068344250,97163130,17601253140,(-4600166835),37452340,989011080,5807137030,115300309,175589221,9826913840]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr19,_fqr20,_fqr38,_fqr3,_fqr5,_fqr32,_fqr22,_fqr33,_fqr11,_fqr24,_fqr25,_fqr26,_fqr27,_fqr43],[4,110570016,196854104,2008139116,2586654280,1702644832,1802974712,400,581779060,1433101476,1965382768,3499140568,(-920033367),7490468,197802216,1180860032,58177906]⟩]
private theorem _fqk11:FQ.allOk 16 _fqc11=true:=by decide +kernel
@[reducible] private noncomputable def _fqc12:List FQ.C:=[⟨[_fqr258,_fqr1,_fqr18,_fqr19,_fqr20,_fqr38,_fqr3,_fqr5,_fqr22,_fqr33,_fqr11,_fqr24,_fqr25,_fqr26,_fqr27,_fqr70,_fqr44],[20,552850080,984270520,14840372825,18751062000,8513224160,9014873560,2000,7165507380,9826913840,20404598140,(-4600166835),37452340,989011080,5904300160,87266859,203622671]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr19,_fqr20,_fqr38,_fqr3,_fqr5,_fqr32,_fqr22,_fqr33,_fqr11,_fqr24,_fqr25,_fqr26,_fqr27,_fqr45],[12,331710048,590562312,6606196408,7759962840,5107934496,5408924136,1200,1163558120,4299304428,5896148304,10497421704,(-2760100101),22471404,593406648,3542580096,29088953]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr19,_fqr20,_fqr38,_fqr3,_fqr5,_fqr32,_fqr22,_fqr33,_fqr11,_fqr24,_fqr25,_fqr26,_fqr27,_fqr46],[24,663420096,1181124624,15539509056,20174158160,10215868992,10817848272,2400,1163558120,8598608856,11792296608,23321959648,(-5520200202),44942808,1186813296,7085160192,29088953]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr38,_fqr3,_fqr5,_fqr54,_fqr22,_fqr10,_fqr11,_fqr24,_fqr25,_fqr26,_fqr27,_fqr70,_fqr57,_fqr41],[20,552850080,984270520,18580307315,9014873560,2000,4221904765,1800667620,5364839760,10577684300,(-4600166835),37452340,989011080,539460400,115300309,175589221,9826913840]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr20,_fqr21,_fqr38,_fqr3,_fqr5,_fqr32,_fqr22,_fqr11,_fqr58,_fqr24,_fqr25,_fqr26,_fqr27,_fqr43],[4,110570016,196854104,2501141584,1965382768,1702644832,1802974712,400,581779060,1433101476,3456384220,42756348,(-920033367),7490468,197802216,1180860032,58177906]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr20,_fqr21,_fqr38,_fqr3,_fqr5,_fqr22,_fqr11,_fqr58,_fqr24,_fqr25,_fqr26,_fqr27,_fqr70,_fqr44],[20,552850080,984270520,8724144030,9826913840,8513224160,9014873560,2000,7165507380,15391139155,5013458985,(-4600166835),37452340,989011080,5904300160,87266859,203622671]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr20,_fqr21,_fqr38,_fqr3,_fqr5,_fqr32,_fqr22,_fqr11,_fqr58,_fqr24,_fqr25,_fqr26,_fqr27,_fqr45],[12,331710048,590562312,6339866632,5896148304,5107934496,5408924136,1200,1163558120,4299304428,9787373600,710048104,(-2760100101),22471404,593406648,3542580096,29088953]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr20,_fqr21,_fqr38,_fqr3,_fqr5,_fqr22,_fqr11,_fqr58,_fqr24,_fqr25,_fqr26,_fqr27,_fqr70,_fqr59],[20,552850080,984270520,8724144030,9826913840,8513224160,9014873560,2000,7165507380,15391139155,5013458985,(-4600166835),37452340,989011080,5904300160,87266859,203622671]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr38,_fqr3,_fqr5,_fqr7,_fqr54,_fqr22,_fqr10,_fqr11,_fqr24,_fqr25,_fqr26,_fqr70,_fqr60,_fqr41],[380,10504151520,18701139880,348636108460,171282597640,38000,285605660,74070567800,23677331520,112467308700,190440648440,(-87403169865),711594460,18791210520,2366295092,526767663,186711362960]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr38,_fqr3,_fqr5,_fqr54,_fqr22,_fqr10,_fqr11,_fqr24,_fqr25,_fqr26,_fqr27,_fqr70,_fqr61,_fqr41],[800,22114003200,39370820800,746724077020,360594942400,80000,165364406180,72026704800,214593590400,423107372000,(-184006673400),1498093600,39560443200,21578416000,5314369244,526767663,393076553600]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr20,_fqr21,_fqr38,_fqr3,_fqr5,_fqr32,_fqr22,_fqr11,_fqr24,_fqr25,_fqr26,_fqr27,_fqr49,_fqr43],[40,1105700160,1968541040,24797634100,19440045940,17240230060,18029747120,4000,6031572340,14331014760,34563842200,(-9200333670),74904680,1978022160,11808600320,10689087,571089973]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr38,_fqr71,_fqr3,_fqr5,_fqr72,_fqr10,_fqr11,_fqr24,_fqr25,_fqr26,_fqr73],[4,110570016,196854104,3043425047,10201091019,825002261,274014257,368597256,1802974712,400,53295451,1117799671,6758749520,(-1075448819),7490468,197802216,63060361]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr38,_fqr71,_fqr3,_fqr72,_fqr74,_fqr10,_fqr11,_fqr24,_fqr25,_fqr16,_fqr17],[24,663420096,1181124624,2180158227,49603439690,22102431758,2400809874,508953789,10817848272,508953789,63060361,8976971022,23904561816,(-3678037030),44942808,2400,1186813296]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr20,_fqr21,_fqr3,_fqr5,_fqr32,_fqr22,_fqr74,_fqr33,_fqr10,_fqr75,_fqr76,_fqr27,_fqr77,_fqr35],[12,331710048,590562312,2449711588,4358316124,5408924136,1200,13988096064,3380179164,116355812,13987904064,1617260136,(-5675345057),22471404,5415994320,593406648,13988096064]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr38,_fqr3,_fqr5,_fqr32,_fqr22,_fqr11,_fqr75,_fqr76,_fqr27,_fqr77,_fqr40],[4,110570016,196854104,915424938,6077328640,1965382768,539086712,1802974712,400,581779060,1433101476,5826256808,(-920033367),7490468,1180860032,197802216,58177906]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr31,_fqr20,_fqr3,_fqr5,_fqr32,_fqr7,_fqr8,_fqr33,_fqr10,_fqr11,_fqr75,_fqr76,_fqr77,_fqr47],[4,110570016,196854104,70779942,2501269584,1802974712,400,1745337180,252241444,2866202952,801824648,2866202952,1172024328,(-920033367),7490468,197802216,58177906]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr20,_fqr21,_fqr38,_fqr3,_fqr5,_fqr22,_fqr33,_fqr11,_fqr75,_fqr76,_fqr27,_fqr77,_fqr39,_fqr51],[4,110570016,196854104,3750212400,1135470526,829976242,1802974712,400,1433101476,829912242,4080919628,(-920033367),7490468,1180860032,197802216,872668590,58177906]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr31,_fqr2,_fqr3,_fqr5,_fqr32,_fqr7,_fqr22,_fqr74,_fqr33,_fqr10,_fqr75,_fqr76,_fqr77,_fqr52],[300,8292751200,14764057800,4740246840,83300869628,135223103400,30000,279761921280,4481102640,575902716,577545956,257531754360,110371983720,(-66114772745),561785100,14835166200,3497024016]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr31,_fqr2,_fqr3,_fqr5,_fqr32,_fqr7,_fqr8,_fqr33,_fqr10,_fqr11,_fqr75,_fqr76,_fqr77,_fqr70],[4,110570016,196854104,244933286,989404776,1802974712,400,4072453420,252241444,539086712,2954787544,1702644832,8466208,(-920033367),7490468,197802216,58177906]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr38,_fqr71,_fqr3,_fqr5,_fqr72,_fqr10,_fqr11,_fqr75,_fqr76,_fqr73,_fqr77],[4,110570016,196854104,3043425047,10201091019,825002261,274014257,368597256,1802974712,400,53295451,1117799671,6758749520,(-1075448819),7490468,63060361,197802216]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr20,_fqr38,_fqr3,_fqr5,_fqr72,_fqr33,_fqr10,_fqr11,_fqr23,_fqr58,_fqr86,_fqr87,_fqr73,_fqr77],[4,110570016,196854104,2464236403,1011208769,1802974712,400,53295451,825002261,1117799671,2890322212,368597256,3131232796,1075448819,7490468,63060361,197802216]⟩,⟨[_fqr258,_fqr1,_fqr18,_fqr19,_fqr20,_fqr3,_fqr5,_fqr7,_fqr22,_fqr69,_fqr33,_fqr10,_fqr11,_fqr86,_fqr87,_fqr34,_fqr77],[12,331710048,590562312,11714130904,24957180552,5408924136,1200,692685810,64038522,1745337180,11132159844,1617260136,13988096064,2178321041,22471404,116355812,593406648]⟩,⟨[_fqr259,_fqr98,_fqr31,_fqr2,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr88,_fqr89,_fqr99,_fqr16,_fqr100,_fqr101,_fqr102,_fqr103],[1,49213526,2584448835,1123329363,425375993,25367685,100,29088953,63060361,208758181,507792557,27642504,1001074373,1284023485,1872617,741918423,49450554]⟩,⟨[_fqr259,_fqr98,_fqr31,_fqr2,_fqr21,_fqr3,_fqr4,_fqr13,_fqr6,_fqr22,_fqr88,_fqr99,_fqr16,_fqr108,_fqr101,_fqr102,_fqr105],[12,590562312,15605104200,775209424,2703538888,3073341688,2335582448,1200,349067436,756724332,7085160192,331710048,16075232932,85614091,22471404,10934191304,593406648]⟩,⟨[_fqr259,_fqr98,_fqr31,_fqr2,_fqr21,_fqr3,_fqr4,_fqr13,_fqr6,_fqr22,_fqr88,_fqr99,_fqr16,_fqr24,_fqr110,_fqr105,_fqr102],[12,590562312,15605104200,775209424,2703538888,3073341688,2335582448,1200,349067436,756724332,7085160192,331710048,16075232932,153028303,22471404,593406648,10934191304]⟩,⟨[_fqr259,_fqr98,_fqr31,_fqr2,_fqr21,_fqr3,_fqr4,_fqr13,_fqr6,_fqr22,_fqr88,_fqr24,_fqr110,_fqr113,_fqr102,_fqr114,_fqr105],[12,590562312,15605104200,775209424,2703538888,3073341688,2335582448,1200,349067436,756724332,7085160192,153028303,22471404,16075232932,10934191304,(-331710048),593406648]⟩,⟨[_fqr259,_fqr98,_fqr31,_fqr2,_fqr21,_fqr3,_fqr4,_fqr13,_fqr6,_fqr22,_fqr88,_fqr24,_fqr110,_fqr102,_fqr115,_fqr116,_fqr105],[12,590562312,15605104200,775209424,2703538888,3073341688,2335582448,1200,349067436,756724332,7085160192,153028303,22471404,10934191304,(-15964662916),110570016,593406648]⟩,⟨[_fqr259,_fqr98,_fqr31,_fqr2,_fqr21,_fqr3,_fqr4,_fqr13,_fqr6,_fqr22,_fqr88,_fqr24,_fqr110,_fqr102,_fqr117,_fqr118,_fqr105],[12,590562312,15605104200,775209424,2703538888,3073341688,2335582448,1200,349067436,756724332,7085160192,153028303,22471404,10934191304,15743522884,331710048,593406648]⟩,⟨[_fqr259,_fqr31,_fqr2,_fqr21,_fqr3,_fqr4,_fqr13,_fqr6,_fqr22,_fqr88,_fqr99,_fqr122,_fqr123,_fqr125,_fqr75,_fqr14,_fqr105],[12,10464062572,11709400728,2703538888,3073341688,2335582448,1200,349067436,756724332,7085160192,331710048,5793149676,5141041628,22471404,85614091,590562312,593406648]⟩,⟨[_fqr259,_fqr1,_fqr2,_fqr3,_fqr13,_fqr6,_fqr7,_fqr54,_fqr89,_fqr9,_fqr260,_fqr151,_fqr158,_fqr149,_fqr157,_fqr55,_fqr234],[1,27642504,423201490,450743678,100,29088953,63060361,583895612,21000,716529738,(-338233307),510404977,49213526,1872617,49450554,1594252406,583874612]⟩,⟨[_fqr259,_fqr1,_fqr31,_fqr20,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr133,_fqr151,_fqr158,_fqr149,_fqr157,_fqr261,_fqr65,_fqr29],[2,55285008,2600850700,2013280588,563233049,338254307,200,58177906,126120722,962192043,1020809954,98427052,3745234,98901108,2733547826,1433101476,1283580287]⟩,⟨[_fqr259,_fqr1,_fqr31,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr54,_fqr260,_fqr151,_fqr158,_fqr149,_fqr157,_fqr55,_fqr65,_fqr262],[3,82927512,1167728224,768335422,583895612,300,87266859,189181083,2733547826,153028303,1531214931,147640578,5617851,148351662,2447174770,2149652214,2251465460]⟩]
private theorem _fqk12:FQ.allOk 16 _fqc12=true:=by decide +kernel
@[reducible] private noncomputable def _fqc13:List FQ.C:=[⟨[_fqr259,_fqr1,_fqr31,_fqr2,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr133,_fqr151,_fqr158,_fqr149,_fqr157,_fqr63,_fqr65,_fqr266],[6,165855024,2335456448,4349902617,1689699147,1014762921,600,174533718,378362166,153028303,3062429862,295281156,11235702,296703324,4894349540,4299304428,5467095652]⟩]
private theorem _fqk13:FQ.allOk 16 _fqc13=true:=by decide +kernel
@[reducible] private noncomputable def _fqc14:List FQ.C:=[⟨[_fqr97,_fqr98,_fqr2,_fqr20,_fqr106,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr107,_fqr99,_fqr16,_fqr100,_fqr108,_fqr101,_fqr109,_fqr103],[60,2959457580,35188941192,21897412876,18385493492,5091565116,22720818084,6000,1742619300,3870593280,14050168900,2717651100,36692980824,12437460780,2428711137,471805800,32435662392,2468712060]⟩,⟨[_fqr97,_fqr98,_fqr19,_fqr2,_fqr20,_fqr106,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr107,_fqr99,_fqr16,_fqr108,_fqr101,_fqr109,_fqr105],[60,2959457580,12437460780,22751480412,9459952096,18385493492,5091565116,22720818084,6000,1742619300,3870593280,14050168900,2717651100,36692980824,4897423197,471805800,32435662392,2468712060]⟩,⟨[_fqr97,_fqr98,_fqr19,_fqr2,_fqr20,_fqr106,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr107,_fqr99,_fqr16,_fqr24,_fqr110,_fqr105,_fqr109],[60,2959457580,12437460780,22751480412,9459952096,18385493492,5091565116,22720818084,6000,1742619300,3870593280,14050168900,2717651100,36692980824,6312840597,471805800,2468712060,32435662392]⟩,⟨[_fqr97,_fqr98,_fqr19,_fqr2,_fqr20,_fqr106,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr107,_fqr24,_fqr110,_fqr113,_fqr109,_fqr114,_fqr105],[60,2959457580,12437460780,22751480412,9459952096,18385493492,5091565116,22720818084,6000,1742619300,3870593280,14050168900,6312840597,471805800,36692980824,32435662392,(-2717651100),2468712060]⟩,⟨[_fqr97,_fqr98,_fqr19,_fqr2,_fqr20,_fqr106,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr107,_fqr24,_fqr110,_fqr109,_fqr115,_fqr116,_fqr105],[60,2959457580,12437460780,22751480412,9459952096,18385493492,5091565116,22720818084,6000,1742619300,3870593280,14050168900,6312840597,471805800,32435662392,(-35787097124),905883700,2468712060]⟩,⟨[_fqr97,_fqr98,_fqr19,_fqr2,_fqr20,_fqr106,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr107,_fqr24,_fqr110,_fqr109,_fqr117,_fqr118,_fqr105],[60,2959457580,12437460780,22751480412,9459952096,18385493492,5091565116,22720818084,6000,1742619300,3870593280,14050168900,6312840597,471805800,32435662392,33975329724,2717651100,2468712060]⟩,⟨[_fqr97,_fqr98,_fqr2,_fqr21,_fqr3,_fqr13,_fqr128,_fqr22,_fqr88,_fqr107,_fqr99,_fqr100,_fqr122,_fqr123,_fqr129,_fqr125,_fqr86,_fqr105],[4,197297172,5248088392,2891176132,1854158880,400,116174620,258039552,1945430816,116174620,181176740,1412117708,1878556264,466779036,3775881564,31453720,663214963,164580804]⟩,⟨[_fqr97,_fqr98,_fqr2,_fqr21,_fqr3,_fqr13,_fqr128,_fqr22,_fqr88,_fqr107,_fqr99,_fqr100,_fqr122,_fqr123,_fqr129,_fqr130,_fqr131,_fqr105],[4,197297172,5248088392,2891176132,1854158880,400,116174620,258039552,1945430816,116174620,181176740,1412117708,1878556264,466779036,3775881564,568853803,31453720,164580804]⟩,⟨[_fqr97,_fqr98,_fqr2,_fqr21,_fqr3,_fqr13,_fqr128,_fqr22,_fqr88,_fqr107,_fqr99,_fqr100,_fqr122,_fqr123,_fqr129,_fqr132,_fqr110,_fqr105],[4,197297172,5248088392,2891176132,1854158880,400,116174620,258039552,1945430816,116174620,181176740,1412117708,1878556264,466779036,3775881564,568853803,31453720,164580804]⟩,⟨[_fqr97,_fqr1,_fqr2,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr22,_fqr88,_fqr16,_fqr100,_fqr133,_fqr14,_fqr138,_fqr134,_fqr139,_fqr137],[2,90588370,31316169,590574877,336504563,200,58087310,16516429,112503347,1180010196,2574095986,414582026,60459791,98648586,900990622,15726860,900990622,82290402]⟩,⟨[_fqr97,_fqr1,_fqr2,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr22,_fqr88,_fqr16,_fqr100,_fqr133,_fqr14,_fqr134,_fqr139,_fqr138,_fqr137],[2,90588370,31316169,590574877,336504563,200,58087310,16516429,112503347,1180010196,2574095986,414582026,60459791,98648586,15726860,900990622,900990622,82290402]⟩,⟨[_fqr97,_fqr1,_fqr2,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr22,_fqr88,_fqr16,_fqr100,_fqr133,_fqr147,_fqr143,_fqr144,_fqr139,_fqr146],[2,90588370,31316169,590574877,336504563,200,58087310,16516429,112503347,1180010196,2574095986,414582026,60459791,900990622,98648586,15726860,900990622,82290402]⟩,⟨[_fqr97,_fqr1,_fqr2,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr22,_fqr88,_fqr16,_fqr100,_fqr133,_fqr143,_fqr144,_fqr139,_fqr147,_fqr146],[2,90588370,31316169,590574877,336504563,200,58087310,16516429,112503347,1180010196,2574095986,414582026,60459791,98648586,15726860,900990622,900990622,82290402]⟩,⟨[_fqr97,_fqr1,_fqr2,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr22,_fqr88,_fqr100,_fqr133,_fqr151,_fqr143,_fqr149,_fqr139,_fqr152,_fqr146],[2,90588370,31316169,590574877,336504563,200,58087310,16516429,112503347,1180010196,414582026,60459791,1029866502,98648586,15726860,900990622,900990622,82290402]⟩,⟨[_fqr97,_fqr1,_fqr20,_fqr78,_fqr4,_fqr13,_fqr6,_fqr7,_fqr107,_fqr16,_fqr100,_fqr178,_fqr179,_fqr180,_fqr75,_fqr14,_fqr181,_fqr105],[12,543530220,20140733166,6686836306,2209748462,1200,348523860,774118656,2810033780,9480433032,7507274398,5019782242,6713417718,(-7829816022),2605251663,591891516,94361160,493742412]⟩,⟨[_fqr97,_fqr1,_fqr98,_fqr31,_fqr2,_fqr3,_fqr13,_fqr6,_fqr7,_fqr8,_fqr107,_fqr16,_fqr100,_fqr180,_fqr182,_fqr77,_fqr137,_fqr183],[4,181176740,197297172,343915320,5719287144,1854158880,400,116174620,258039552,12765425932,5191819904,8323906804,1173079372,(-5191819904),(-336504563),31453720,164580804,7573606028]⟩,⟨[_fqr97,_fqr1,_fqr98,_fqr20,_fqr106,_fqr78,_fqr4,_fqr13,_fqr6,_fqr7,_fqr100,_fqr180,_fqr151,_fqr182,_fqr77,_fqr137,_fqr184,_fqr65],[4,181176740,197297172,4103639048,372132768,555684688,2409843568,400,116174620,258039552,829164052,(-372132768),1315467468,868417221,31453720,164580804,4475611812,2810033780]⟩,⟨[_fqr97,_fqr1,_fqr98,_fqr19,_fqr2,_fqr3,_fqr4,_fqr13,_fqr6,_fqr185,_fqr88,_fqr16,_fqr180,_fqr182,_fqr77,_fqr137,_fqr186,_fqr187],[20,905883700,986485860,4145820260,7583826804,1697188372,7573606028,2000,580873100,12520096632,1530072268,11325109908,(-10811887464),2104280199,157268600,822904020,1290197760,10811887464]⟩,⟨[_fqr97,_fqr1,_fqr19,_fqr2,_fqr20,_fqr78,_fqr4,_fqr13,_fqr6,_fqr7,_fqr107,_fqr16,_fqr178,_fqr180,_fqr188,_fqr14,_fqr26,_fqr189],[60,2717651100,30822954272,9457552036,9459952096,13293928376,4335324592,6000,1742619300,3870593280,14050168900,33975329724,18385493492,(-32435662392),6312840597,2959457580,471805800,2468712060]⟩,⟨[_fqr97,_fqr1,_fqr98,_fqr2,_fqr20,_fqr78,_fqr13,_fqr6,_fqr22,_fqr107,_fqr16,_fqr178,_fqr180,_fqr192,_fqr17,_fqr146,_fqr193,_fqr194],[12,543530220,591891516,322473860,2077882944,3876836408,1200,348523860,774118656,2293954676,7848023388,4719656524,(-7013611200),1350314573,94361160,493742412,7207148680,6329684144]⟩,⟨[_fqr97,_fqr1,_fqr98,_fqr19,_fqr2,_fqr3,_fqr4,_fqr13,_fqr6,_fqr22,_fqr107,_fqr100,_fqr180,_fqr151,_fqr192,_fqr17,_fqr146,_fqr195],[36,1630590660,1775674548,15783388216,34682221116,7248116872,9439313048,3600,1045571580,2322355968,6881864028,12644977264,(-6881864028),4773868980,1691115457,283083480,1481227236,20965889012]⟩,⟨[_fqr97,_fqr1,_fqr19,_fqr2,_fqr3,_fqr13,_fqr128,_fqr107,_fqr100,_fqr196,_fqr180,_fqr197,_fqr151,_fqr198,_fqr14,_fqr131,_fqr199,_fqr200],[12,543530220,701629256,5973843060,5562476640,1200,154994196,2164934900,9509976896,6601471480,18762122056,1854946508,17297557204,(-3254798721),591891516,94361160,493742412,193529664]⟩,⟨[_fqr97,_fqr1,_fqr3,_fqr13,_fqr22,_fqr180,_fqr151,_fqr198,_fqr14,_fqr131,_fqr199,_fqr27,_fqr217,_fqr218,_fqr55,_fqr219,_fqr220,_fqr221],[4,181176740,1854158880,400,1405016890,2273103886,6605940776,(-877609975),197297172,31453720,164580804,1146977338,2273103886,10458509490,4091795390,5375371824,116174620,2164421648]⟩,⟨[_fqr97,_fqr1,_fqr31,_fqr106,_fqr3,_fqr13,_fqr22,_fqr151,_fqr14,_fqr131,_fqr198,_fqr199,_fqr27,_fqr222,_fqr55,_fqr223,_fqr219,_fqr224],[42,1902355770,7250500484,11365519430,19468668240,4200,14752677345,21627196542,2071620306,330264060,2718890664,1728098442,12043262049,1136551943,66831442398,1053270376,15956723030,70470832022]⟩,⟨[_fqr97,_fqr1,_fqr19,_fqr2,_fqr3,_fqr13,_fqr22,_fqr180,_fqr151,_fqr198,_fqr14,_fqr131,_fqr199,_fqr27,_fqr225,_fqr222,_fqr55,_fqr226],[4,181176740,2477451632,2106540752,1854158880,400,1405016890,2643075812,7345884628,(-917377663),197297172,31453720,164580804,1146977338,2062202712,58087310,6364899276,3710490292]⟩,⟨[_fqr97,_fqr1,_fqr3,_fqr13,_fqr22,_fqr180,_fqr151,_fqr198,_fqr14,_fqr131,_fqr199,_fqr27,_fqr217,_fqr222,_fqr218,_fqr55,_fqr227,_fqr219],[36,1630590660,16687429920,3600,12645152010,17481855208,53501307452,(-5734068127),1775674548,283083480,1481227236,10322796042,14776328148,270552706,71670710812,42507765336,504466168,37015132764]⟩,⟨[_fqr97,_fqr1,_fqr19,_fqr2,_fqr3,_fqr13,_fqr22,_fqr180,_fqr151,_fqr198,_fqr14,_fqr131,_fqr199,_fqr27,_fqr225,_fqr55,_fqr227,_fqr226],[4,181176740,3639197832,4546207772,1854158880,400,1405016890,1190893062,4441519128,(-336504563),197297172,31453720,164580804,1146977338,1190893062,6364899276,116174620,4000926842]⟩,⟨[_fqr97,_fqr1,_fqr21,_fqr3,_fqr13,_fqr7,_fqr100,_fqr180,_fqr197,_fqr151,_fqr198,_fqr14,_fqr131,_fqr199,_fqr222,_fqr63,_fqr228,_fqr65],[12,543530220,1089984016,5562476640,1200,774118656,2487492156,4218737144,9897098428,14616673300,(-2752132989),591891516,94361160,493742412,174261930,(-24071172056),2476117844,8430101340]⟩,⟨[_fqr97,_fqr1,_fqr31,_fqr2,_fqr106,_fqr13,_fqr22,_fqr180,_fqr151,_fqr198,_fqr14,_fqr131,_fqr199,_fqr27,_fqr236,_fqr55,_fqr237,_fqr224],[8,362353480,2988656696,12568384064,486541380,800,2810033780,(-1648287580),822890848,1510828931,394594344,62907440,329161608,2293954676,116174620,15053290952,3708317760,13382337028]⟩,⟨[_fqr97,_fqr1,_fqr19,_fqr20,_fqr3,_fqr13,_fqr22,_fqr100,_fqr196,_fqr180,_fqr151,_fqr198,_fqr14,_fqr131,_fqr199,_fqr27,_fqr246,_fqr247],[4,181176740,1185666928,3596525356,1854158880,400,1405016890,9961424632,4022655128,11000550904,7970214300,(-1498250763),197297172,31453720,164580804,1146977338,1648287580,116174620]⟩,⟨[_fqr97,_fqr1,_fqr98,_fqr19,_fqr2,_fqr3,_fqr13,_fqr128,_fqr107,_fqr100,_fqr196,_fqr180,_fqr197,_fqr151,_fqr132,_fqr248,_fqr200,_fqr105],[12,543530220,591891516,701629256,5973843060,5562476640,1200,154994196,2164934900,9509976896,6601471480,18762122056,1854946508,17297557204,3254798721,94361160,193529664,493742412]⟩,⟨[_fqr97,_fqr1,_fqr98,_fqr20,_fqr3,_fqr13,_fqr22,_fqr100,_fqr180,_fqr197,_fqr151,_fqr132,_fqr248,_fqr27,_fqr225,_fqr217,_fqr222,_fqr105],[12,543530220,591891516,14960534884,5562476640,1200,4215050670,3281326360,4218737144,7420980584,14616673300,2752132989,94361160,3440932014,1386133828,1089984016,174261930,493742412]⟩]
private theorem _fqk14:FQ.allOk 17 _fqc14=true:=by decide +kernel
@[reducible] private noncomputable def _fqc15:List FQ.C:=[⟨[_fqr97,_fqr1,_fqr98,_fqr31,_fqr3,_fqr13,_fqr22,_fqr100,_fqr196,_fqr180,_fqr197,_fqr249,_fqr151,_fqr132,_fqr248,_fqr27,_fqr236,_fqr105],[12,543530220,591891516,4575222616,5562476640,1200,4215050670,6053594016,617433518,109681254,4131585603,2671961463,14616673300,2752132989,94361160,3440932014,174261930,493742412]⟩,⟨[_fqr97,_fqr1,_fqr98,_fqr19,_fqr20,_fqr3,_fqr13,_fqr22,_fqr100,_fqr196,_fqr180,_fqr151,_fqr132,_fqr248,_fqr27,_fqr246,_fqr247,_fqr105],[4,181176740,197297172,1185666928,3596525356,1854158880,400,1405016890,9961424632,4022655128,11000550904,7970214300,1498250763,31453720,1146977338,1648287580,116174620,164580804]⟩,⟨[_fqr97,_fqr1,_fqr98,_fqr19,_fqr2,_fqr3,_fqr13,_fqr128,_fqr107,_fqr100,_fqr196,_fqr180,_fqr197,_fqr151,_fqr110,_fqr250,_fqr200,_fqr105],[12,543530220,591891516,701629256,5973843060,5562476640,1200,154994196,2164934900,9509976896,6601471480,18762122056,1854946508,17297557204,94361160,3254798721,193529664,493742412]⟩,⟨[_fqr97,_fqr1,_fqr98,_fqr20,_fqr3,_fqr13,_fqr22,_fqr100,_fqr180,_fqr197,_fqr151,_fqr110,_fqr250,_fqr27,_fqr225,_fqr217,_fqr222,_fqr105],[12,543530220,591891516,14960534884,5562476640,1200,4215050670,3281326360,4218737144,7420980584,14616673300,94361160,2752132989,3440932014,1386133828,1089984016,174261930,493742412]⟩,⟨[_fqr97,_fqr1,_fqr98,_fqr21,_fqr3,_fqr13,_fqr22,_fqr100,_fqr196,_fqr180,_fqr197,_fqr249,_fqr151,_fqr110,_fqr250,_fqr27,_fqr236,_fqr105],[12,543530220,591891516,4575222616,5562476640,1200,4215050670,1478371400,617433518,109681254,4131585603,2671961463,14616673300,94361160,2752132989,3440932014,174261930,493742412]⟩,⟨[_fqr97,_fqr1,_fqr98,_fqr19,_fqr20,_fqr3,_fqr13,_fqr22,_fqr100,_fqr196,_fqr180,_fqr151,_fqr110,_fqr250,_fqr27,_fqr246,_fqr247,_fqr105],[4,181176740,197297172,1185666928,3596525356,1854158880,400,1405016890,9961424632,4022655128,11000550904,7970214300,31453720,1498250763,1146977338,1648287580,116174620,164580804]⟩,⟨[_fqr97,_fqr98,_fqr19,_fqr2,_fqr20,_fqr78,_fqr4,_fqr13,_fqr6,_fqr7,_fqr107,_fqr178,_fqr180,_fqr251,_fqr114,_fqr26,_fqr189,_fqr252],[60,2959457580,30822954272,9457552036,9459952096,13293928376,4335324592,6000,1742619300,3870593280,14050168900,18385493492,(-32435662392),(-36692980824),(-2717651100),471805800,2468712060,6312840597]⟩,⟨[_fqr97,_fqr19,_fqr2,_fqr20,_fqr78,_fqr4,_fqr13,_fqr6,_fqr7,_fqr107,_fqr178,_fqr180,_fqr251,_fqr114,_fqr26,_fqr189,_fqr253,_fqr14],[60,30822954272,9457552036,9459952096,13293928376,4335324592,6000,1742619300,3870593280,14050168900,18385493492,(-32435662392),(-36692980824),(-2717651100),471805800,2468712060,6312840597,2959457580]⟩,⟨[_fqr97,_fqr98,_fqr19,_fqr3,_fqr13,_fqr128,_fqr107,_fqr100,_fqr196,_fqr180,_fqr197,_fqr251,_fqr114,_fqr26,_fqr189,_fqr254,_fqr55,_fqr200],[12,591891516,6675472316,5562476640,1200,154994196,2164934900,3536133836,6601471480,18762122056,1854946508,16754026984,(-543530220),94361160,493742412,3254798721,5973843060,193529664]⟩,⟨[_fqr97,_fqr98,_fqr31,_fqr20,_fqr3,_fqr13,_fqr22,_fqr100,_fqr180,_fqr197,_fqr251,_fqr114,_fqr26,_fqr189,_fqr254,_fqr27,_fqr225,_fqr222],[12,591891516,1089984016,11690582836,5562476640,1200,4215050670,1101358328,4218737144,7420980584,14073143080,(-543530220),94361160,493742412,2752132989,3440932014,2476117844,174261930]⟩,⟨[_fqr97,_fqr98,_fqr31,_fqr3,_fqr13,_fqr22,_fqr100,_fqr196,_fqr180,_fqr197,_fqr249,_fqr251,_fqr114,_fqr26,_fqr189,_fqr254,_fqr27,_fqr236],[12,591891516,4575222616,5562476640,1200,4215050670,6053594016,617433518,109681254,4131585603,2671961463,14073143080,(-543530220),94361160,493742412,2752132989,3440932014,174261930]⟩,⟨[_fqr97,_fqr98,_fqr19,_fqr20,_fqr3,_fqr13,_fqr22,_fqr100,_fqr196,_fqr180,_fqr251,_fqr114,_fqr26,_fqr189,_fqr254,_fqr27,_fqr246,_fqr247],[4,197297172,1185666928,3596525356,1854158880,400,1405016890,9961424632,4022655128,11000550904,7789037560,(-181176740),31453720,164580804,1498250763,1146977338,1648287580,116174620]⟩,⟨[_fqr97,_fqr98,_fqr19,_fqr2,_fqr20,_fqr78,_fqr4,_fqr13,_fqr6,_fqr7,_fqr107,_fqr178,_fqr180,_fqr115,_fqr116,_fqr26,_fqr189,_fqr255],[60,2959457580,30822954272,9457552036,9459952096,13293928376,4335324592,6000,1742619300,3870593280,14050168900,18385493492,(-32435662392),(-35787097124),905883700,471805800,2468712060,6312840597]⟩,⟨[_fqr97,_fqr19,_fqr2,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr107,_fqr196,_fqr178,_fqr197,_fqr115,_fqr116,_fqr26,_fqr189,_fqr256,_fqr14],[36,13898630504,12941391840,9356551188,1891698348,3600,1045571580,2322355968,8430101340,3716563844,2719590192,7602209496,2584281220,543530220,283083480,1481227236,(-722896797),1775674548]⟩,⟨[_fqr97,_fqr98,_fqr31,_fqr3,_fqr13,_fqr7,_fqr128,_fqr8,_fqr107,_fqr100,_fqr196,_fqr180,_fqr197,_fqr115,_fqr116,_fqr26,_fqr189,_fqr257],[12,591891516,4226698756,5562476640,1200,774118656,348523860,1561025574,3330375638,11475112814,4412398042,10255342348,1072302344,8677938060,181176740,94361160,493742412,1706561409]⟩,⟨[_fqr97,_fqr98,_fqr19,_fqr2,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr107,_fqr196,_fqr178,_fqr180,_fqr197,_fqr117,_fqr118,_fqr26,_fqr189],[6,295945758,2477082150,2156898640,1077494000,315283058,600,174261930,387059328,1405016890,539105441,694230631,(-481931198),1026069317,30684654,271765110,47180580,246871206]⟩,⟨[_fqr259,_fqr98,_fqr31,_fqr2,_fqr20,_fqr106,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr107,_fqr99,_fqr16,_fqr108,_fqr101,_fqr109,_fqr103],[20,984270520,26008507000,7720308864,3041428192,6157186384,1477505712,7537367848,2000,581779060,1261207220,4777004920,552850080,12213133148,976044289,37452340,10934191304,989011080]⟩,⟨[_fqr259,_fqr98,_fqr31,_fqr2,_fqr20,_fqr106,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr107,_fqr99,_fqr16,_fqr108,_fqr101,_fqr109,_fqr105],[20,984270520,26008507000,7720308864,3041428192,6157186384,1477505712,7537367848,2000,581779060,1261207220,4777004920,552850080,12213133148,1965055369,37452340,10934191304,989011080]⟩,⟨[_fqr259,_fqr98,_fqr31,_fqr2,_fqr20,_fqr106,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr107,_fqr99,_fqr16,_fqr24,_fqr110,_fqr105,_fqr109],[20,984270520,26008507000,7720308864,3041428192,6157186384,1477505712,7537367848,2000,581779060,1261207220,4777004920,552850080,12213133148,2077412389,37452340,989011080,10934191304]⟩,⟨[_fqr259,_fqr98,_fqr31,_fqr2,_fqr20,_fqr106,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr107,_fqr24,_fqr110,_fqr113,_fqr109,_fqr114,_fqr105],[20,984270520,26008507000,7720308864,3041428192,6157186384,1477505712,7537367848,2000,581779060,1261207220,4777004920,2077412389,37452340,12213133148,10934191304,(-552850080),989011080]⟩,⟨[_fqr259,_fqr98,_fqr31,_fqr2,_fqr20,_fqr106,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr107,_fqr24,_fqr110,_fqr109,_fqr115,_fqr116,_fqr105],[20,984270520,26008507000,7720308864,3041428192,6157186384,1477505712,7537367848,2000,581779060,1261207220,4777004920,2077412389,37452340,10934191304,(-12028849788),184283360,989011080]⟩,⟨[_fqr259,_fqr98,_fqr31,_fqr2,_fqr20,_fqr106,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr107,_fqr24,_fqr110,_fqr109,_fqr117,_fqr118,_fqr105],[20,984270520,26008507000,7720308864,3041428192,6157186384,1477505712,7537367848,2000,581779060,1261207220,4777004920,2077412389,37452340,10934191304,11660283068,552850080,989011080]⟩,⟨[_fqr259,_fqr98,_fqr31,_fqr2,_fqr21,_fqr3,_fqr13,_fqr128,_fqr22,_fqr88,_fqr107,_fqr99,_fqr122,_fqr123,_fqr129,_fqr125,_fqr86,_fqr105],[4,196854104,4615615776,5199979924,4248001184,1802974712,400,116355812,252241444,2012652628,116355812,110570016,1931049892,469729812,3731852192,7490468,593437335,197802216]⟩,⟨[_fqr259,_fqr98,_fqr31,_fqr2,_fqr21,_fqr3,_fqr13,_fqr128,_fqr22,_fqr88,_fqr107,_fqr99,_fqr122,_fqr123,_fqr129,_fqr130,_fqr131,_fqr105],[4,196854104,4615615776,5199979924,4248001184,1802974712,400,116355812,252241444,2012652628,116355812,110570016,1931049892,469729812,3731852192,570965931,7490468,197802216]⟩,⟨[_fqr259,_fqr98,_fqr31,_fqr2,_fqr21,_fqr3,_fqr13,_fqr128,_fqr22,_fqr88,_fqr107,_fqr99,_fqr122,_fqr123,_fqr129,_fqr132,_fqr110,_fqr105],[4,196854104,4615615776,5199979924,4248001184,1802974712,400,116355812,252241444,2012652628,116355812,110570016,1931049892,469729812,3731852192,570965931,7490468,197802216]⟩,⟨[_fqr259,_fqr1,_fqr31,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr22,_fqr88,_fqr16,_fqr100,_fqr133,_fqr14,_fqr138,_fqr134,_fqr139,_fqr137],[12,331710048,17839490270,3379398294,2029525842,1200,349067436,234576409,522147923,7554313010,15743522884,2234386070,306056606,590562312,5467095652,22471404,5467095652,593406648]⟩,⟨[_fqr259,_fqr1,_fqr31,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr22,_fqr88,_fqr16,_fqr100,_fqr133,_fqr14,_fqr134,_fqr139,_fqr138,_fqr137],[12,331710048,17839490270,3379398294,2029525842,1200,349067436,234576409,522147923,7554313010,15743522884,2234386070,306056606,590562312,22471404,5467095652,5467095652,593406648]⟩,⟨[_fqr259,_fqr1,_fqr31,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr22,_fqr88,_fqr16,_fqr100,_fqr133,_fqr147,_fqr143,_fqr144,_fqr139,_fqr146],[12,331710048,17839490270,3379398294,2029525842,1200,349067436,234576409,522147923,7554313010,15743522884,2234386070,306056606,5467095652,590562312,22471404,5467095652,593406648]⟩,⟨[_fqr259,_fqr1,_fqr31,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr22,_fqr88,_fqr16,_fqr100,_fqr133,_fqr143,_fqr144,_fqr139,_fqr147,_fqr146],[12,331710048,17839490270,3379398294,2029525842,1200,349067436,234576409,522147923,7554313010,15743522884,2234386070,306056606,590562312,22471404,5467095652,5467095652,593406648]⟩,⟨[_fqr259,_fqr1,_fqr31,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr22,_fqr88,_fqr100,_fqr133,_fqr151,_fqr143,_fqr149,_fqr139,_fqr152,_fqr146],[12,331710048,17839490270,3379398294,2029525842,1200,349067436,234576409,522147923,7554313010,2234386070,306056606,6124859724,590562312,22471404,5467095652,5467095652,593406648]⟩,⟨[_fqr259,_fqr1,_fqr31,_fqr21,_fqr3,_fqr13,_fqr6,_fqr89,_fqr154,_fqr260,_fqr151,_fqr158,_fqr149,_fqr157,_fqr55,_fqr263,_fqr187,_fqr200],[4,110570016,4886399595,138293600,1802974712,400,53295451,6119204108,1604995732,2243772440,2041619908,196854104,7490468,197802216,6238716024,7093596230,315301805,63060361]⟩,⟨[_fqr259,_fqr1,_fqr31,_fqr21,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr133,_fqr151,_fqr158,_fqr149,_fqr139,_fqr157,_fqr63,_fqr65,_fqr152],[6,165855024,7802552100,1117193035,1689699147,1014762921,600,174533718,378362166,153028303,3062429862,295281156,11235702,2733547826,296703324,3777156505,4299304428,2733547826]⟩]
private theorem _fqk15:FQ.allOk 17 _fqc15=true:=by decide +kernel
@[reducible] private noncomputable def _fqc16:List FQ.C:=[⟨[_fqr259,_fqr1,_fqr31,_fqr20,_fqr78,_fqr4,_fqr13,_fqr6,_fqr22,_fqr107,_fqr16,_fqr178,_fqr179,_fqr180,_fqr75,_fqr14,_fqr181,_fqr105],[12,331710048,11217753192,2828824344,3877960160,512182280,1200,349067436,756724332,2361720064,7373282420,4387351008,942781448,(-6749071072),1435003723,590562312,22471404,593406648]⟩,⟨[_fqr259,_fqr1,_fqr98,_fqr31,_fqr106,_fqr78,_fqr13,_fqr6,_fqr7,_fqr107,_fqr16,_fqr178,_fqr180,_fqr182,_fqr77,_fqr137,_fqr65,_fqr269],[2,55285008,98427052,2013158588,415191682,689008550,200,58177906,126120722,7513000,1415095316,795247953,(-1217952635),228496823,3745234,98901108,1410562476,207555841]⟩,⟨[_fqr259,_fqr1,_fqr98,_fqr31,_fqr2,_fqr78,_fqr13,_fqr6,_fqr7,_fqr107,_fqr16,_fqr178,_fqr180,_fqr182,_fqr77,_fqr137,_fqr65,_fqr270],[12,331710048,590562312,10418184800,1660766728,3303667936,1200,349067436,756724332,1705844728,5999421804,4356296036,(-6062140764),1163385097,22471404,593406648,3481074672,830623364]⟩,⟨[_fqr259,_fqr1,_fqr98,_fqr31,_fqr2,_fqr3,_fqr4,_fqr13,_fqr6,_fqr185,_fqr88,_fqr16,_fqr180,_fqr182,_fqr77,_fqr137,_fqr186,_fqr187],[20,552850080,984270520,26008507000,7720308864,1477505712,7537367848,2000,581779060,12595438032,1735576728,11660283068,(-10934191304),2077412389,37452340,989011080,1261207220,10934191304]⟩,⟨[_fqr259,_fqr1,_fqr31,_fqr2,_fqr20,_fqr78,_fqr4,_fqr13,_fqr6,_fqr22,_fqr107,_fqr16,_fqr178,_fqr180,_fqr188,_fqr14,_fqr26,_fqr189],[60,1658550240,57031547408,6599470136,6601870136,16561456456,1618129952,6000,1745337180,3783621660,11808600320,34980849204,20993973592,(-32802573912),6232237167,2952811560,112357020,2967033240]⟩,⟨[_fqr259,_fqr1,_fqr98,_fqr31,_fqr2,_fqr106,_fqr78,_fqr13,_fqr6,_fqr7,_fqr107,_fqr16,_fqr178,_fqr180,_fqr192,_fqr17,_fqr146,_fqr65],[20,552850080,984270520,18471139152,1660446728,1661246728,6059862136,2000,581779060,1261207220,1735576728,11660283068,7537367848,(-10934191304),2077412389,37452340,989011080,9124284576]⟩,⟨[_fqr259,_fqr1,_fqr98,_fqr31,_fqr2,_fqr3,_fqr4,_fqr13,_fqr6,_fqr185,_fqr88,_fqr16,_fqr180,_fqr192,_fqr17,_fqr146,_fqr186,_fqr187],[20,552850080,984270520,26008507000,7720308864,1477505712,7537367848,2000,581779060,12595438032,1735576728,11660283068,(-10934191304),2077412389,37452340,989011080,1261207220,10934191304]⟩,⟨[_fqr259,_fqr1,_fqr31,_fqr21,_fqr3,_fqr13,_fqr128,_fqr88,_fqr107,_fqr196,_fqr180,_fqr197,_fqr151,_fqr198,_fqr14,_fqr131,_fqr199,_fqr200],[36,995130144,25883477341,8938673528,16226772408,3600,479659059,5627308629,4831028483,17614459955,51329726686,9499018994,50576192724,(-9679039371),1771686936,67414212,1780219944,567543249]⟩,⟨[_fqr259,_fqr1,_fqr31,_fqr20,_fqr21,_fqr3,_fqr13,_fqr22,_fqr180,_fqr151,_fqr198,_fqr14,_fqr131,_fqr199,_fqr27,_fqr225,_fqr222,_fqr271],[20,552850080,92357375760,114747662712,146632710832,9014873560,2000,7165507380,106688810520,223585720580,(-42031213295),984270520,37452340,989011080,5904300160,66348868760,4033994176,7486209292]⟩,⟨[_fqr259,_fqr1,_fqr3,_fqr13,_fqr22,_fqr100,_fqr196,_fqr180,_fqr151,_fqr198,_fqr14,_fqr131,_fqr199,_fqr27,_fqr222,_fqr272,_fqr55,_fqr273],[8,221140032,3605949424,800,2866202952,852665941,1694579887,9325397376,15955715020,(-1840066734),393708208,14980936,395604432,2361720064,116355812,9561488854,11901353307,3078099595]⟩,⟨[_fqr259,_fqr1,_fqr31,_fqr21,_fqr3,_fqr13,_fqr22,_fqr180,_fqr151,_fqr198,_fqr14,_fqr131,_fqr199,_fqr27,_fqr217,_fqr55,_fqr220,_fqr274],[12,331710048,530368504,1397708960,5408924136,1200,4299304428,(-530620504),5063618716,(-1014762921),590562312,22471404,593406648,3542580096,7537367848,10195952064,349067436,8067988352]⟩,⟨[_fqr259,_fqr1,_fqr31,_fqr21,_fqr3,_fqr13,_fqr7,_fqr180,_fqr197,_fqr151,_fqr198,_fqr14,_fqr131,_fqr199,_fqr222,_fqr63,_fqr228,_fqr65],[12,331710048,15605104200,3517873508,5408924136,1200,756724332,4123611976,9864484088,14372083676,(-2760100101),590562312,22471404,593406648,174533718,(-23844780988),2378274796,8598608856]⟩,⟨[_fqr259,_fqr1,_fqr31,_fqr2,_fqr106,_fqr13,_fqr22,_fqr180,_fqr151,_fqr198,_fqr14,_fqr131,_fqr199,_fqr27,_fqr236,_fqr55,_fqr237,_fqr224],[4,110570016,7528817640,6245627812,269543356,400,1433101476,(-851322416),338975076,749361439,196854104,7490468,197802216,1180860032,58177906,7540567744,1802974712,6677579224]⟩,⟨[_fqr259,_fqr1,_fqr31,_fqr20,_fqr3,_fqr13,_fqr22,_fqr100,_fqr196,_fqr180,_fqr151,_fqr198,_fqr14,_fqr131,_fqr199,_fqr27,_fqr246,_fqr247],[4,110570016,4822915076,3647895288,1802974712,400,1433101476,10024904912,4046813924,11019576000,7893516212,(-1501812427),196854104,7490468,197802216,1180860032,1702644832,116355812]⟩,⟨[_fqr259,_fqr1,_fqr98,_fqr31,_fqr21,_fqr3,_fqr13,_fqr128,_fqr88,_fqr107,_fqr196,_fqr180,_fqr197,_fqr151,_fqr132,_fqr248,_fqr200,_fqr105],[36,995130144,1771686936,25883477341,8938673528,16226772408,3600,479659059,5627308629,4831028483,17614459955,51329726686,9499018994,50576192724,9679039371,67414212,567543249,1780219944]⟩,⟨[_fqr259,_fqr1,_fqr98,_fqr31,_fqr20,_fqr21,_fqr3,_fqr13,_fqr22,_fqr180,_fqr197,_fqr151,_fqr132,_fqr248,_fqr27,_fqr217,_fqr222,_fqr105],[12,331710048,590562312,10848554608,19088231396,5896148304,5408924136,1200,4299304428,4123611976,7486209292,14372083676,2760100101,22471404,3542580096,2378274796,174533718,593406648]⟩,⟨[_fqr259,_fqr1,_fqr98,_fqr31,_fqr3,_fqr13,_fqr22,_fqr100,_fqr196,_fqr180,_fqr197,_fqr249,_fqr151,_fqr132,_fqr248,_fqr27,_fqr236,_fqr105],[12,331710048,590562312,22613652068,5408924136,1200,4299304428,5896148304,740691964,476738712,4181388732,2564128596,14372083676,2760100101,22471404,3542580096,174533718,593406648]⟩,⟨[_fqr259,_fqr1,_fqr98,_fqr31,_fqr20,_fqr3,_fqr13,_fqr22,_fqr100,_fqr196,_fqr180,_fqr151,_fqr132,_fqr248,_fqr27,_fqr246,_fqr247,_fqr105],[4,110570016,196854104,4822915076,3647895288,1802974712,400,1433101476,10024904912,4046813924,11019576000,7893516212,1501812427,7490468,1180860032,1702644832,116355812,197802216]⟩,⟨[_fqr259,_fqr1,_fqr98,_fqr31,_fqr21,_fqr3,_fqr13,_fqr128,_fqr88,_fqr107,_fqr196,_fqr180,_fqr197,_fqr151,_fqr110,_fqr250,_fqr200,_fqr105],[36,995130144,1771686936,25883477341,8938673528,16226772408,3600,479659059,5627308629,4831028483,17614459955,51329726686,9499018994,50576192724,67414212,9679039371,567543249,1780219944]⟩,⟨[_fqr259,_fqr1,_fqr98,_fqr31,_fqr20,_fqr21,_fqr3,_fqr13,_fqr22,_fqr180,_fqr197,_fqr151,_fqr110,_fqr250,_fqr27,_fqr217,_fqr222,_fqr105],[12,331710048,590562312,10848554608,19088231396,5896148304,5408924136,1200,4299304428,4123611976,7486209292,14372083676,22471404,2760100101,3542580096,2378274796,174533718,593406648]⟩,⟨[_fqr259,_fqr1,_fqr98,_fqr31,_fqr21,_fqr3,_fqr13,_fqr22,_fqr196,_fqr180,_fqr197,_fqr249,_fqr151,_fqr110,_fqr250,_fqr27,_fqr236,_fqr105],[12,331710048,590562312,16717503764,5896148304,5408924136,1200,4299304428,740691964,476738712,4181388732,2564128596,14372083676,22471404,2760100101,3542580096,174533718,593406648]⟩,⟨[_fqr259,_fqr1,_fqr98,_fqr31,_fqr20,_fqr3,_fqr13,_fqr22,_fqr100,_fqr196,_fqr180,_fqr151,_fqr110,_fqr250,_fqr27,_fqr246,_fqr247,_fqr105],[4,110570016,196854104,4822915076,3647895288,1802974712,400,1433101476,10024904912,4046813924,11019576000,7893516212,7490468,1501812427,1180860032,1702644832,116355812,197802216]⟩,⟨[_fqr259,_fqr1,_fqr98,_fqr20,_fqr21,_fqr3,_fqr13,_fqr22,_fqr100,_fqr196,_fqr180,_fqr151,_fqr110,_fqr250,_fqr27,_fqr246,_fqr247,_fqr105],[4,110570016,196854104,3647895288,4822915076,1802974712,400,1433101476,5201989836,4046813924,11019576000,7893516212,7490468,1501812427,1180860032,1702644832,116355812,197802216]⟩,⟨[_fqr259,_fqr98,_fqr31,_fqr2,_fqr20,_fqr78,_fqr4,_fqr13,_fqr6,_fqr22,_fqr107,_fqr178,_fqr180,_fqr251,_fqr114,_fqr26,_fqr189,_fqr252],[60,2952811560,57031547408,6599470136,6601870136,16561456456,1618129952,6000,1745337180,3783621660,11808600320,20993973592,(-32802573912),(-36639399444),(-1658550240),112357020,2967033240,6232237167]⟩,⟨[_fqr259,_fqr31,_fqr2,_fqr20,_fqr78,_fqr4,_fqr13,_fqr6,_fqr22,_fqr107,_fqr178,_fqr180,_fqr251,_fqr114,_fqr26,_fqr189,_fqr253,_fqr14],[60,57031547408,6599470136,6601870136,16561456456,1618129952,6000,1745337180,3783621660,11808600320,20993973592,(-32802573912),(-36639399444),(-1658550240),112357020,2967033240,6232237167,2952811560]⟩,⟨[_fqr259,_fqr98,_fqr31,_fqr106,_fqr3,_fqr13,_fqr6,_fqr128,_fqr107,_fqr196,_fqr180,_fqr251,_fqr114,_fqr26,_fqr189,_fqr55,_fqr254,_fqr200],[492,24213054792,308602713793,43837173713,221765889576,49200,4562727675,1992612798,91659573022,290431823594,776573458860,628938760060,(-13600111968),921327564,24329672568,692712610730,123154749387,7756424403]⟩,⟨[_fqr259,_fqr98,_fqr20,_fqr21,_fqr3,_fqr13,_fqr22,_fqr180,_fqr251,_fqr114,_fqr26,_fqr189,_fqr254,_fqr27,_fqr225,_fqr217,_fqr222,_fqr282],[20,984270520,207105038472,208204294672,9014873560,2000,7165507380,106688810520,223032870500,(-552850080),37452340,989011080,42031213295,5904300160,35563076840,30785791920,4033994176,7486209292]⟩,⟨[_fqr259,_fqr98,_fqr31,_fqr106,_fqr3,_fqr13,_fqr22,_fqr196,_fqr197,_fqr251,_fqr114,_fqr26,_fqr189,_fqr55,_fqr254,_fqr27,_fqr217,_fqr283],[12,590562312,3591096676,6670279392,5408924136,1200,4299304428,265310252,1132398708,4731908668,(-331710048),22471404,593406648,8727085404,1014762921,3542580096,5874348636,349067436]⟩,⟨[_fqr259,_fqr98,_fqr31,_fqr106,_fqr3,_fqr13,_fqr22,_fqr196,_fqr180,_fqr251,_fqr114,_fqr26,_fqr189,_fqr55,_fqr254,_fqr27,_fqr284,_fqr236],[12,590562312,25966041254,808630068,5408924136,1200,4299304428,6677579224,17478770424,14040373628,(-331710048),22471404,593406648,25974092418,2760100101,3542580096,3352389186,174533718]⟩,⟨[_fqr259,_fqr98,_fqr20,_fqr21,_fqr3,_fqr13,_fqr22,_fqr100,_fqr196,_fqr180,_fqr251,_fqr114,_fqr26,_fqr189,_fqr254,_fqr27,_fqr246,_fqr247],[4,196854104,3647895288,4822915076,1802974712,400,1433101476,5201989836,4046813924,11019576000,7782946196,(-110570016),7490468,197802216,1501812427,1180860032,1702644832,116355812]⟩,⟨[_fqr259,_fqr98,_fqr31,_fqr2,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr180,_fqr251,_fqr114,_fqr26,_fqr189,_fqr63,_fqr228,_fqr65,_fqr252],[20,984270520,26008507000,7720308864,1477505712,7537367848,2000,581779060,1261207220,(-10934191304),(-12213133148),(-552850080),37452340,989011080,1735576728,(-10934191304),14331014760,2077412389]⟩,⟨[_fqr259,_fqr31,_fqr2,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr180,_fqr251,_fqr114,_fqr26,_fqr189,_fqr63,_fqr228,_fqr65,_fqr253,_fqr14],[20,26008507000,7720308864,1477505712,7537367848,2000,581779060,1261207220,(-10934191304),(-12213133148),(-552850080),37452340,989011080,1735576728,(-10934191304),14331014760,2077412389,984270520]⟩]
private theorem _fqk16:FQ.allOk 17 _fqc16=true:=by decide +kernel
@[reducible] private noncomputable def _fqc17:List FQ.C:=[⟨[_fqr259,_fqr98,_fqr31,_fqr21,_fqr3,_fqr13,_fqr7,_fqr180,_fqr197,_fqr251,_fqr114,_fqr26,_fqr189,_fqr63,_fqr228,_fqr65,_fqr254,_fqr222],[12,590562312,15605104200,3517873508,5408924136,1200,756724332,4123611976,9864484088,14040373628,(-331710048),22471404,593406648,(-23844780988),2378274796,8598608856,2760100101,174533718]⟩,⟨[_fqr259,_fqr98,_fqr31,_fqr2,_fqr20,_fqr78,_fqr4,_fqr13,_fqr6,_fqr22,_fqr107,_fqr178,_fqr180,_fqr115,_fqr116,_fqr26,_fqr189,_fqr255],[60,2952811560,57031547408,6599470136,6601870136,16561456456,1618129952,6000,1745337180,3783621660,11808600320,20993973592,(-32802573912),(-36086549364),552850080,112357020,2967033240,6232237167]⟩,⟨[_fqr259,_fqr31,_fqr2,_fqr78,_fqr4,_fqr13,_fqr6,_fqr22,_fqr107,_fqr196,_fqr178,_fqr180,_fqr115,_fqr116,_fqr26,_fqr189,_fqr256,_fqr14],[36,33888834938,4949962602,8451453093,475737711,3600,1047202308,2270172996,7085160192,825233767,12101243895,(-16710702786),(-19011181564),331710048,67414212,1780219944,3244202040,1771686936]⟩,⟨[_fqr259,_fqr98,_fqr31,_fqr20,_fqr21,_fqr3,_fqr13,_fqr128,_fqr22,_fqr107,_fqr196,_fqr180,_fqr197,_fqr115,_fqr116,_fqr26,_fqr189,_fqr257],[12,590562312,11912311648,6291099600,10352272984,5408924136,1200,349067436,756724332,2361720064,3343725116,8018522720,3177033856,8565864668,110570016,22471404,593406648,1712897793]⟩,⟨[_fqr259,_fqr98,_fqr31,_fqr2,_fqr3,_fqr4,_fqr13,_fqr6,_fqr22,_fqr107,_fqr196,_fqr178,_fqr180,_fqr197,_fqr117,_fqr118,_fqr26,_fqr189],[12,590562312,12738145886,4467138565,1508451689,158579237,1200,349067436,756724332,2361720064,996011709,1870946605,(-1244631542),2162801360,348450196,331710048,22471404,593406648]⟩]
private theorem _fqk17:FQ.allOk 17 _fqc17=true:=by decide +kernel
@[reducible] private noncomputable def _fqc18:List FQ.C:=[⟨[_fqr97,_fqr1,_fqr19,_fqr2,_fqr20,_fqr106,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr107,_fqr16,_fqr133,_fqr14,_fqr134,_fqr135,_fqr136,_fqr137],[30,1358825550,6218730390,5062899609,4729976048,9192746746,8858623155,5047568445,3000,871309650,1935296640,7025084450,16987664862,6312840597,1479728790,235902900,4054457799,4054457799,1234356030]⟩,⟨[_fqr97,_fqr1,_fqr19,_fqr2,_fqr20,_fqr106,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr107,_fqr16,_fqr133,_fqr143,_fqr144,_fqr135,_fqr145,_fqr146],[30,1358825550,6218730390,5062899609,4729976048,9192746746,8858623155,5047568445,3000,871309650,1935296640,7025084450,16987664862,6312840597,1479728790,235902900,4054457799,4054457799,1234356030]⟩,⟨[_fqr97,_fqr1,_fqr19,_fqr2,_fqr20,_fqr106,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr107,_fqr16,_fqr133,_fqr143,_fqr149,_fqr135,_fqr150,_fqr146],[30,1358825550,6218730390,5062899609,4729976048,9192746746,8858623155,5047568445,3000,871309650,1935296640,7025084450,16987664862,6312840597,1479728790,235902900,4054457799,4054457799,1234356030]⟩,⟨[_fqr97,_fqr1,_fqr19,_fqr2,_fqr20,_fqr106,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr107,_fqr16,_fqr133,_fqr150,_fqr143,_fqr149,_fqr135,_fqr146],[30,1358825550,6218730390,5062899609,4729976048,9192746746,8858623155,5047568445,3000,871309650,1935296640,7025084450,16987664862,6312840597,4054457799,1479728790,235902900,4054457799,1234356030]⟩,⟨[_fqr97,_fqr1,_fqr19,_fqr2,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr8,_fqr107,_fqr154,_fqr133,_fqr155,_fqr156,_fqr151,_fqr149,_fqr135,_fqr157],[2,90588370,414582026,216733082,590574877,336504563,200,58087310,129019776,1393542064,394594344,807387961,191991239,336936043,98648586,240677814,15726860,98648586,82290402]⟩,⟨[_fqr97,_fqr2,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr22,_fqr88,_fqr99,_fqr100,_fqr133,_fqr167,_fqr113,_fqr168,_fqr165,_fqr139,_fqr152,_fqr169],[2,31316169,590574877,336504563,200,58087310,16516429,112503347,1180010196,90588370,414582026,60459791,98648586,302361748,82290402,15726860,853810042,590580652,47180580]⟩,⟨[_fqr97,_fqr19,_fqr2,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr154,_fqr99,_fqr100,_fqr133,_fqr155,_fqr113,_fqr168,_fqr165,_fqr139,_fqr170,_fqr169],[2,171889866,535376334,590574877,336504563,200,58087310,129019776,702508445,90588370,242692160,60459791,675950031,302361748,82290402,15726860,164580804,98648586,47180580]⟩,⟨[_fqr259,_fqr1,_fqr31,_fqr2,_fqr20,_fqr106,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr107,_fqr16,_fqr133,_fqr14,_fqr134,_fqr135,_fqr136,_fqr137],[10,276425040,13004253500,1782742043,1520714096,3078593192,2816165245,1691271535,1000,290889530,630603610,2388502460,5830141534,2077412389,492135260,18726170,1366773913,1366773913,494505540]⟩,⟨[_fqr259,_fqr1,_fqr31,_fqr2,_fqr20,_fqr106,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr107,_fqr16,_fqr133,_fqr143,_fqr144,_fqr135,_fqr145,_fqr146],[10,276425040,13004253500,1782742043,1520714096,3078593192,2816165245,1691271535,1000,290889530,630603610,2388502460,5830141534,2077412389,492135260,18726170,1366773913,1366773913,494505540]⟩,⟨[_fqr259,_fqr1,_fqr31,_fqr2,_fqr20,_fqr106,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr107,_fqr16,_fqr133,_fqr143,_fqr149,_fqr135,_fqr150,_fqr146],[10,276425040,13004253500,1782742043,1520714096,3078593192,2816165245,1691271535,1000,290889530,630603610,2388502460,5830141534,2077412389,492135260,18726170,1366773913,1366773913,494505540]⟩,⟨[_fqr259,_fqr1,_fqr31,_fqr2,_fqr20,_fqr106,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr107,_fqr16,_fqr133,_fqr150,_fqr143,_fqr149,_fqr135,_fqr146],[10,276425040,13004253500,1782742043,1520714096,3078593192,2816165245,1691271535,1000,290889530,630603610,2388502460,5830141534,2077412389,1366773913,492135260,18726170,1366773913,494505540]⟩,⟨[_fqr259,_fqr1,_fqr31,_fqr2,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr8,_fqr107,_fqr9,_fqr133,_fqr155,_fqr156,_fqr151,_fqr149,_fqr135,_fqr157],[6,165855024,5373193530,739419423,1689699147,1014762921,600,174533718,378362166,1673428014,1181124624,2429358570,546736511,1069196042,295281156,700180614,11235702,295281156,296703324]⟩,⟨[_fqr259,_fqr31,_fqr21,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr22,_fqr88,_fqr99,_fqr133,_fqr167,_fqr113,_fqr168,_fqr165,_fqr139,_fqr152,_fqr169],[12,15605104200,2234386070,3379398294,2029525842,1200,349067436,234576409,522147923,7554313010,331710048,306056606,590562312,1586009604,593406648,22471404,5399681440,3622305832,67414212]⟩,⟨[_fqr259,_fqr31,_fqr2,_fqr3,_fqr4,_fqr13,_fqr6,_fqr22,_fqr88,_fqr9,_fqr99,_fqr133,_fqr155,_fqr113,_fqr168,_fqr165,_fqr170,_fqr268,_fqr169],[6,4653354288,1133290593,1689699147,1014762921,600,174533718,378362166,393382284,3149197812,165855024,153028303,2250483628,793004802,296703324,11235702,295281156,593406648,33707106]⟩]
private theorem _fqk18:FQ.allOk 18 _fqc18=true:=by decide +kernel
@[reducible] private noncomputable def _fqc19:List FQ.C:=[⟨[_fqr97,_fqr19,_fqr2,_fqr20,_fqr106,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr107,_fqr99,_fqr133,_fqr14,_fqr156,_fqr113,_fqr159,_fqr160,_fqr135,_fqr161],[30,6218730390,5062899609,4729976048,9192746746,8858623155,5047568445,3000,871309650,1935296640,7025084450,1358825550,6312840597,601691751,878037039,18346490412,1234356030,235902900,3346749099,707708700]⟩,⟨[_fqr97,_fqr19,_fqr2,_fqr20,_fqr106,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr107,_fqr99,_fqr133,_fqr156,_fqr162,_fqr113,_fqr159,_fqr160,_fqr135,_fqr163],[42,8706222546,6125352651,4696552864,11425785242,12402072417,7066595823,4200,1219833510,2709415296,9835118230,1902355770,8356623435,1859028984,212591322,27610500180,1728098442,330264060,5315225868,1203383502]⟩,⟨[_fqr97,_fqr19,_fqr2,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr8,_fqr107,_fqr99,_fqr100,_fqr133,_fqr156,_fqr113,_fqr164,_fqr165,_fqr163,_fqr166,_fqr135],[2,181062020,239131925,590574877,336504563,200,58087310,129019776,344933102,583316664,90588370,233520006,254898679,98648586,885678412,82290402,15726860,414893402,250312598,145829166]⟩,⟨[_fqr97,_fqr19,_fqr2,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr8,_fqr107,_fqr154,_fqr99,_fqr100,_fqr133,_fqr156,_fqr113,_fqr164,_fqr165,_fqr163,_fqr135],[2,181062020,239131925,590574877,336504563,200,58087310,129019776,1346183494,583316664,500625196,90588370,233520006,254898679,98648586,885678412,82290402,15726860,164580804,145829166]⟩,⟨[_fqr259,_fqr31,_fqr2,_fqr20,_fqr106,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr107,_fqr99,_fqr133,_fqr14,_fqr156,_fqr113,_fqr159,_fqr160,_fqr135,_fqr161],[10,13004253500,1782742043,1520714096,3078593192,2816165245,1691271535,1000,290889530,630603610,2388502460,276425040,2077412389,170550937,321584323,6106566574,494505540,18726170,1310595403,56178510]⟩,⟨[_fqr259,_fqr31,_fqr2,_fqr20,_fqr106,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr107,_fqr99,_fqr133,_fqr156,_fqr162,_fqr113,_fqr159,_fqr160,_fqr135,_fqr163],[14,18205954900,2222957361,1583236736,3900708220,3942631343,2367780149,1400,407245342,882845054,3343903444,386995056,2771936595,426537404,262451960,9094956202,692307756,26216638,1811152916,341101874]⟩,⟨[_fqr259,_fqr31,_fqr2,_fqr21,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr22,_fqr107,_fqr99,_fqr133,_fqr156,_fqr113,_fqr164,_fqr165,_fqr163,_fqr166,_fqr135],[6,7802552100,1583901425,1823792428,1689699147,1014762921,600,174533718,202639524,175722642,1315953048,165855024,591679319,295281156,2108957850,296703324,11235702,1636920286,1043513638,328988262]⟩,⟨[_fqr259,_fqr31,_fqr2,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr8,_fqr107,_fqr9,_fqr99,_fqr133,_fqr155,_fqr156,_fqr113,_fqr164,_fqr165,_fqr267,_fqr135],[6,5440607742,672005211,1689699147,1014762921,600,174533718,378362166,2010499074,1315953048,2361944358,165855024,591679319,911896214,295281156,2108957850,296703324,11235702,593406648,328988262]⟩]
private theorem _fqk19:FQ.allOk 19 _fqc19=true:=by decide +kernel
end _FQCerts



section
set_option linter.all false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cost700x129q3:MixRules62 .psi 64 ⟨1600091663,1136551943,-1591224819,336504563,961450413,-1297938975,-258941968,0,45294185,1505229988,29043655,64509888,-514933251,100,49324293,0,7863430⟩ 41145201:=by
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
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk8 0 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x3 d0x3)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk8 1 ζ h.q.hc h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x3 d0x3 d0x4)
  ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.pos ut erz az z0x0 z0x1 d0x1 d1x0 d2x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d2x0)
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x1 d2x0 d3x1)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 2 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d0x1 d1x0 d3x2 d3x3 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d4x1)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d1x0 d3x2 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d4x0)
      ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d5x0)
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 8 ζ h.q.hc h.q.hL h.q.hi h.q.hr h.bi h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d0x1 d3x3 d4x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 10 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d4x0 d5x0 d5x1)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 11 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d1x0 d3x3 d4x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d5x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d0x1 d3x3 d4x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 13 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d0x1 d1x0 d3x2 d3x3)
      ·rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases h.zero67 with d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d6x0)
         ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d6x0)
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d7x0)
          ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d1x0 d3x3 d6x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d7x1)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d1x0 d3x3 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d7x0)
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d7x0)
          ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 16 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz re ut erz z0x0 z0x1 d0x1 d1x0 d5x0 d6x0 d6x1 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 17 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x0 d7x0 d7x1)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 18 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz ut ez erz hz.hw z0x0 z0x1 d0x1 d1x0 d3x3 d5x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 19 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz h.limit ut ez erz hz.hw z0x0 z0x1 d0x1 d1x0 d5x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 20 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz h.limit ut ez erz hz.hw z0x0 z0x1 d0x1 d1x0 d5x0 d7x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 21 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz ut ez erz hz.hw z0x0 z0x1 d0x1 d1x0 d3x3 d5x0 d6x0)
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d7x0)
          ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 22 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz re ut erz z0x0 z0x1 d0x1 d1x0 d3x3 d5x0 d6x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 23 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz h.limit ut ez erz hz.hw z0x0 z0x1 d0x1 d1x0 d5x0 d7x1)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 18 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz ut ez erz hz.hw z0x0 z0x1 d0x1 d1x0 d3x3 d5x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 19 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz h.limit ut ez erz hz.hw z0x0 z0x1 d0x1 d1x0 d5x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 20 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz h.limit ut ez erz hz.hw z0x0 z0x1 d0x1 d1x0 d5x0 d7x0)
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d7x0)
          ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 24 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz re ut erz z0x0 z0x1 d0x1 d1x0 d3x3 d5x0 d6x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 23 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz h.limit ut ez erz hz.hw z0x0 z0x1 d0x1 d1x0 d5x0 d7x1)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d1x0 d3x3 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 19 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz h.limit ut ez erz hz.hw z0x0 z0x1 d0x1 d1x0 d5x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 20 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz h.limit ut ez erz hz.hw z0x0 z0x1 d0x1 d1x0 d5x0 d7x0)
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 25 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 z0x1 d0x0 d0x1 d3x3 d4x0 d5x0 d5x1 d5x5 ve vr)
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d5x0)
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 26 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ezr z0x0 z0x1 d0x1 d4x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 27 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ezr z0x0 z0x1 d0x1 d4x0 d5x1)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 28 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.pay.pole.1 un av ezr z0x0 z0x1 d0x1 d4x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 29 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ezr z0x0 z0x1 d0x1 d4x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 30 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ue ezr z0x0 z0x1 d0x1 d4x0 d5x0)
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d5x0)
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 31 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz ut ezr erz z0x0 z0x1 d0x1 d1x0 d3x3 d4x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk10 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x1)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk10 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d0x1 d1x0 d3x3 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk10 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk10 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d5x0)
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk10 4 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz re ut ezr erz z0x0 z0x1 d0x1 d1x0 d3x3 d4x1 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk10 5 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw z0x0 z0x1 d0x1 d1x0 d5x1)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk10 6 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz hz.hw z0x0 z0x1 d0x1 d1x0 d3x3 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk10 7 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw z0x0 z0x1 d0x1 d1x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d5x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk10 8 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz hz.hw z0x0 z0x1 d0x1 d1x0 d3x3 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d5x0)
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk10 9 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz h.pay.pole.1 re ut ezr erz z0x0 z0x1 d0x1 d3x3 d4x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk10 5 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw z0x0 z0x1 d0x1 d1x0 d5x1)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk10 6 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz hz.hw z0x0 z0x1 d0x1 d1x0 d3x3 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk10 7 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw z0x0 z0x1 d0x1 d1x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk10 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d5x0)
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk10 10 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz re ut ezr erz z0x0 z0x1 d0x1 d1x0 d3x3 d4x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk9 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk10 11 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d5x0 d5x1)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk10 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d0x1 d1x0 d3x3 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk10 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk10 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x0)
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk10 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.bi h.cz h.pay.floor ezr erz z0x0 z0x1 d0x1 d2x1)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk10 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.bi h.pay.floor rb ez ezr erz z0x0 z0x1 d0x1 d0x2)
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d0x0 d2x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk10 14 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit ut rb ez ezr z0x0 z0x1 d0x0 d1x1 d2x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk10 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d2x3)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk10 16 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x1 d2x3)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk10 17 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d0x0 d1x1 d2x2 d2x3)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk10 18 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 ut rb ez ezr z0x0 z0x1 d1x1 d2x3)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk10 19 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x1 d2x3)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d0x0 d1x0)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk10 20 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.bi h.cz h.pay.floor ezr erz z0x0 z0x1 d1x1 d2x1)
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk6 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d0x0 d1x0)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk10 21 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz h.pay.floor ez ezr erz az hz.hw z0x0 z0x1 d1x1 d2x1)
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk10 22 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.pole.1 ut av ez ezr erz z0x0 z0x1 d0x0 d1x1)
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk8 2 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 d0x2)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk8 3 ζ h.q.hc h.q.hL h.q.hi h.bi h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 d0x1 d0x2)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk8 4 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos ut uv uk ez kz kwz z0x1 d0x0 d0x1)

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
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk10 23 ζ h.q.hL h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 uv uk cm hg ie z0x1 d0x0 d1x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk10 24 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos ut uv cm hg ie z0x1 d0x0 d1x0 d1x2)
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 0 ζ h.q.hL h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hg ie z0x0 z0x1 d0x0 d1x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 1 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x2)
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·obtain ⟨d1x0,d1x1,d1x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
    rcases hf with d2x0|d2x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk10 25 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos ut uv cm hg ie z0x0 z0x1 d1x2 d2x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 2 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d1x2 d2x0)
   ·rcases hf with d1x0|d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 2 d0x0 d2x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk10 26 ζ h.q.hL h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos ut uv ie z0x0 z0x1 d0x0 d1x0 d2x1 d3x2)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk10 27 ζ h.q.hL h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos ut uv ie z0x0 z0x1 d1x0 d2x0 d2x1 d3x2)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk10 28 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos ut uv ie z0x0 z0x1 d1x0 d2x0 d2x1 d3x2)
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 2 d0x0 d2x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 3 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 4 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d1x0 d2x0 d2x1 d3x2)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 5 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d1x0 d2x0 d2x1 d3x2)
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 1 z0x0 d0x0)
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk10 29 ζ h.q.hi h.bi h.cz h.pay.pos ut uv cm hg ie ef gr her z0x0 z0x2 d0x1 d1x2)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 2 d0x0 d1x0)
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 3 d0x0 d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 6 ζ h.q.hL h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm ie gr her hw z0x2 d0x0 d1x1)
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 7 ζ h.q.hL h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm ie gr her hw z0x0 z0x2 d0x1)
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 8 ζ h.q.hL h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm ie gr her hw z0x0 z0x1 d0x1)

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
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk18 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg hs hL wax1 d0x0 d2x0 d2x1)
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 9 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hs hL wax0 wax1 d1x0 d2x1)
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 10 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hs hL wax1 d0x0 d3x0 d3x1)
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 10 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hs hL wax1 d0x0 d3x0 d3x1)
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 0 hg d1x1 d3x0)
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 0 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk18 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3)
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 11 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hs wax0 wax1 wax3 d1x0 d2x3)
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 12 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hs wax1 wax3 d0x0 d3x0 d3x3)
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 12 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hs wax1 wax3 d0x0 d3x0 d3x3)
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 1 hg d1x1 d3x0)
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 1 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk18 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3)
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk18 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3)
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk18 3 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax3 d2x0 d3x3)
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 13 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv ie hs g0x0 wax1 wax3 d0x0 d1x0 d3x3)
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 2 hg d1x1 d3x0)
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 2 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk18 4 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un av ur hs rv lmu2 g0x0 wax2 d0x0 d2x2)
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk18 4 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un av ur hs rv lmu2 g0x0 wax2 d0x0 d2x2)
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk18 4 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un av ur hs rv lmu g0x0 wax2 d1x0 d2x2)
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk10 30 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.bi h.so h.cz h.pay.pos h.pay.pole.1 ur hs rv g0x0 wax0 wax2 d2x2)
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk19 0 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hs hL lmu2 g0x0 y2 y d0x0 d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk19 1 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hs lmu2 lmu g0x0 y2 y d0x0 d1x0)
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk19 2 ζ h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un av cm ie hs lmu g0x0 y2 y d0x0 d1x0 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk18 5 ζ h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm ie hs lmu2 g0x0 y2 y d0x0 d1x0 d2x0)
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk19 3 ζ h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un av ur cm ie hs lmu g0x0 y2 y d0x0 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk18 6 ζ h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 ur cm ie hs rv g0x0 y2 y d0x0 d1x0 d2x0)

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
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk6 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 14 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie la hw high.eq wax0 wax1 wax2 d0x2)
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases step53 w (70) with d1x0|d1x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 un av hg ie high.eq wax0 wax1 d0x1 d1x0)
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 16 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie high.eq g0x0 wax0 wax1 d0x1 d1x0 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 17 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos um uv hg high.eq wax0 wax1 d0x1 d2x1 d2x2)
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 18 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1 wax3 d0x3)
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (22) with d1x0|d1x0
    ·rcases step53 r (44) with d2x0|d2x0
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk6 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 19 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos ut av hg la high.eq wax0 wax2 d0x2 d1x0 d2x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 20 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos ut av ie high.eq g0x0 wax0 wax2 d0x2 d1x0)
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 21 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d2x1)
    ·rcases splitGap53 h.q.hp (by decide) (20) with d2x0|d2x0
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d2x0)
     ·rcases step53 r (42) with d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 0 h.q.ha hg high.eq d1x1 d2x0 d3x0)
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 p (185) with d5x0|d5x0
        ·rcases splitGap53 h.q.hp (by decide) (21) with d6x0|d6x0
         ·rcases step53 p (158) with d7x0|d7x0
          ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk7 0 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq g0x0 wax0 d1x1 d1x3 d6x0 d7x0)
          ·rcases step53 k (53) with d8x0|d8x0
           ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 22 ζ h.q.hc h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x2 d3x0 d4x0 d6x0 d7x0 d8x0)
           ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 23 ζ h.q.hc h.q.he.2 h.q.ha h.bi h.cz ut g0x0 wax1 wax2 d0x0 d0x2 d1x0 d1x3 d4x0 d5x0 d6x0 d8x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 24 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x3 d4x0 d6x0)
        ·rcases splitGap53 h.q.hp (by decide) (21) with d6x0|d6x0
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 25 ζ h.q.hc h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x2 d1x3 d3x0 d4x0 d5x0 d6x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 26 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d4x0 d5x0 d6x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 27 ζ h.q.hc h.q.hv.2 h.bi h.cz h.pay.pole.1 ie high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d1x3 d4x0 d4x1 d4x5)
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 b (0) with d3x0|d3x0
      ·rcases step53 k (53) with d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk6 4 h.q.he.2 lm high.eq g0x0 wax0 d1x1 d2x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 28 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x3 d2x0 d3x0 d4x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 0 h.q.he.2 h.bi d1x1 d2x0 d3x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 1 h.q.he.2 h.q.hi high.w2 d1x2 d2x0 d2x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 29 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x3)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 29 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x3)
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 30 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 y7 d1x1 d2x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 31 ζ h.q.hc h.q.hL h.q.hv.1 h.bi h.cz ut ie high.eq high.w2 g0x0 wax0 y7 d0x0 d0x1 d0x2 d0x3 d1x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 0 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.cz ut ie lm high.eq high.w2 high.w5 g0x0 wax0 y7 d0x0 d0x3 d1x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1)
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax1 ge8 d1x1 d2x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 3 ζ h.q.hc h.q.hL h.q.hv.1 h.bi h.cz ut ie high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x1 d0x2 d0x3 d1x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 4 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.cz ut ie lm high.eq high.w2 high.w5 g0x0 wax1 ge8 d0x0 d0x3 d1x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 6 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av la high.eq g0x0 g0x1 y y2 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 7 ζ h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av la high.eq g0x0 g0x1 y y2 d0x0 d0x1)
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 8 ζ h.q.hL h.q.he.1 h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 g0x1 y y2 d0x0 d2x0 d3x1)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d2x4)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 9 ζ h.q.hL h.q.he.2 h.q.hv.1 h.bi h.cz ut ie high.eq high.w2 g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 10 ζ h.q.hL h.q.he.2 h.bi h.cz ut ie lm high.eq high.w2 high.w5 g0x0 g0x1 y y2 d0x0 d1x0 d1x3)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 11 ζ h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 11 ζ h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 12 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av la high.eq g0x0 g0x1 y y2 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 13 ζ h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 av lm la high.w2 g0x0 g0x1 y y2 d0x0 d0x1)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 14 ζ h.q.hL h.q.he.2 h.bi h.cz h.pay.pole.1 h.pay.floor un av ie lm high.eq high.w2 g0x0 g0x1 y y2 d0x0)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 15 ζ h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 av lm la high.eq high.w2 g0x0 g0x1 y y2)
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cost700x130q3:MixRules62 .psi 64 ⟨1590495906,1139752228,-1594252406,338254307,962192043,-1300430350,-245641305,0,27642504,5000,29088953,63060361,-510404977,100,49213526,0,1872617⟩ 49450554:=by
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
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk8 5 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 z0x3 d0x3)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk8 6 ζ h.q.hc h.q.hi h.bi h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 z0x3 d0x3 d0x4)
  ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk10 31 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.pos ut erz az z0x0 z0x1 d0x1 d1x0 d2x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d2x0)
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x1 d2x0 d3x1)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 1 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d0x1 d1x0 d3x2 d3x3 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d4x1)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d1x0 d3x2 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d4x0)
      ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d5x0)
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 7 ζ h.q.hc h.q.hL h.q.hi h.q.hr h.bi h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d0x1 d3x3 d4x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 9 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d4x0 d5x0 d5x1)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 10 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d1x0 d3x3 d4x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d5x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d0x1 d3x3 d4x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 12 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d0x1 d1x0 d3x2 d3x3)
      ·rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases h.zero67 with d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d6x0)
         ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d6x0)
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d7x0)
          ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d1x0 d3x3 d6x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d7x1)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d1x0 d3x3 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d7x0)
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d7x0)
          ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 15 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz re ut erz z0x0 z0x1 d0x1 d1x0 d5x0 d6x0 d6x1 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 16 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x0 d7x0 d7x1)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 17 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz ut ez erz hz.hw z0x0 z0x1 d0x1 d1x0 d3x3 d5x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 18 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz h.limit ut ez erz hz.hw z0x0 z0x1 d0x1 d1x0 d5x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 19 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz h.limit ut ez erz hz.hw z0x0 z0x1 d0x1 d1x0 d5x0 d7x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 20 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz ut ez erz hz.hw z0x0 z0x1 d0x1 d1x0 d3x3 d5x0 d6x0)
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d7x0)
          ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 21 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz re ut erz z0x0 z0x1 d0x1 d1x0 d3x3 d5x0 d6x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 22 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz h.limit ut ez erz hz.hw z0x0 z0x1 d0x1 d1x0 d5x0 d7x1)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 17 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz ut ez erz hz.hw z0x0 z0x1 d0x1 d1x0 d3x3 d5x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 18 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz h.limit ut ez erz hz.hw z0x0 z0x1 d0x1 d1x0 d5x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 19 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz h.limit ut ez erz hz.hw z0x0 z0x1 d0x1 d1x0 d5x0 d7x0)
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d7x0)
          ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 23 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz re ut erz z0x0 z0x1 d0x1 d1x0 d3x3 d5x0 d6x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 22 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz h.limit ut ez erz hz.hw z0x0 z0x1 d0x1 d1x0 d5x0 d7x1)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d1x0 d3x3 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 18 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz h.limit ut ez erz hz.hw z0x0 z0x1 d0x1 d1x0 d5x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 19 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz h.limit ut ez erz hz.hw z0x0 z0x1 d0x1 d1x0 d5x0 d7x0)
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 24 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 z0x1 d0x0 d0x1 d3x3 d4x0 d5x0 d5x1 d5x5 ve vr)
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d5x0)
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 25 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ezr z0x0 z0x1 d0x1 d4x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 26 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ezr z0x0 z0x1 d0x1 d4x0 d5x1)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 27 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.pay.pole.1 un av ezr z0x0 z0x1 d0x1 d4x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 28 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ezr z0x0 z0x1 d0x1 d4x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 29 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ue ezr z0x0 z0x1 d0x1 d4x0 d5x0)
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d5x0)
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 30 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz ut ezr erz z0x0 z0x1 d0x1 d1x0 d3x3 d4x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 31 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x1)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d0x1 d1x0 d3x3 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d5x0)
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 3 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz re ut ezr erz z0x0 z0x1 d0x1 d1x0 d3x3 d4x1 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 4 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw z0x0 z0x1 d0x1 d1x0 d5x1)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 5 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz hz.hw z0x0 z0x1 d0x1 d1x0 d3x3 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 6 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw z0x0 z0x1 d0x1 d1x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d5x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 7 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz hz.hw z0x0 z0x1 d0x1 d1x0 d3x3 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d5x0)
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 8 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz h.pay.pole.1 re ut ezr erz z0x0 z0x1 d0x1 d3x3 d4x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 4 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw z0x0 z0x1 d0x1 d1x0 d5x1)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 5 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz hz.hw z0x0 z0x1 d0x1 d1x0 d3x3 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 6 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw z0x0 z0x1 d0x1 d1x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d5x0)
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 9 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz re ut ezr erz z0x0 z0x1 d0x1 d1x0 d3x3 d4x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 10 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d5x0 d5x1)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d0x1 d1x0 d3x3 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x0)
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.bi h.cz h.pay.floor ezr erz z0x0 z0x1 d0x1 d2x1)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.bi h.pay.floor rb ezr erz z0x0 z0x1 d0x1 d0x2)
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d0x0 d2x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 13 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit ut rb ez ezr z0x0 z0x1 d0x0 d1x1 d2x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d2x3)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x1 d2x3)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 16 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d0x0 d1x1 d2x2 d2x3)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 17 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 ut rb ez ezr z0x0 z0x1 d1x1 d2x3)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 18 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x1 d2x3)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d0x0 d1x0)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 19 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.bi h.cz h.pay.floor ezr erz z0x0 z0x1 d1x1 d2x1)
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk6 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d0x0 d1x0)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 20 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz h.pay.floor ez ezr erz az hz.hw z0x0 z0x1 d1x1 d2x1)
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 21 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.pole.1 ut av ez ezr erz z0x0 z0x1 d0x0 d1x1)
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk8 7 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 d0x2)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk8 8 ζ h.q.hc h.q.hL h.q.hi h.bi h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 d0x1 d0x2)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk8 9 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos ut uv uk ez kz kwz z0x1 d0x0 d0x1)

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
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 22 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 uv uk cm hg ie z0x1 d0x0 d1x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 23 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos ut uv cm hg z0x0 z0x1 d0x0 d1x2)
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 16 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 17 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x2)
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·obtain ⟨d1x0,d1x1,d1x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
    rcases hf with d2x0|d2x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 24 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos ut uv cm hg z0x0 z0x1 d1x2 d2x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 18 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d1x2 d2x0)
   ·rcases hf with d1x0|d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 2 d0x0 d2x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 25 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos ut uv z0x0 z0x1 d0x0 d1x0 d2x1 d3x2)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 26 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos ut uv z0x0 z0x1 d1x0 d2x0 d2x1 d3x2)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 27 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos ut uv z0x0 z0x1 d1x0 d2x0 d2x1 d3x2)
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 2 d0x0 d2x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 19 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 20 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d1x0 d2x0 d2x1 d3x2)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 21 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d1x0 d2x0 d2x1 d3x2)
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 1 z0x0 d0x0)
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 28 ζ h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos ut uv cm gr her z0x2 d0x0 d0x1 d1x2)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 2 d0x0 d1x0)
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 3 d0x0 d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 22 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm gr her hw z0x2 d0x0 d1x1)
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 23 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm gr her hw z0x0 z0x2 d0x1)
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 24 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm gr her hw z0x0 z0x1 d0x1)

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
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk18 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg hs hL wax1 d0x0 d2x0 d2x1)
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 25 ζ h.q.hc h.q.he.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hs hL wax0 wax1 d1x0 d2x1)
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 26 ζ h.q.hc h.q.he.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hs hL wax1 d0x0 d3x0 d3x1)
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 26 ζ h.q.hc h.q.he.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hs hL wax1 d0x0 d3x0 d3x1)
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 0 hg d1x1 d3x0)
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 0 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk18 8 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3)
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 27 ζ h.q.hc h.q.he.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hs wax0 wax1 wax3 d1x0 d2x3)
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 28 ζ h.q.hc h.q.he.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hs wax1 wax3 d0x0 d3x0 d3x3)
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 28 ζ h.q.hc h.q.he.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hs wax1 wax3 d0x0 d3x0 d3x3)
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 1 hg d1x1 d3x0)
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 1 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk18 9 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3)
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk18 9 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3)
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk18 10 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax3 d2x0 d3x3)
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 29 ζ h.q.hc h.q.he.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv ie hs g0x0 wax1 wax3 d0x0 d1x0 d3x3)
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 2 hg d1x1 d3x0)
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 2 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk18 11 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un av ue hs rv lmu2 g0x0 wax2 d0x0 d2x2)
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk18 11 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un av ue hs rv lmu2 g0x0 wax2 d0x0 d2x2)
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk18 11 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un av ue hs rv lmu g0x0 wax2 d1x0 d2x2)
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (0) with d4x0|d4x0
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 29 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 re uk ue hk g0x0 wax0 wax2 d2x2 d3x0 d4x0)
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases step53 i (0) with d6x0|d6x0
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 30 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so h.cz h.pay.pos h.pay.pole.1 hs g0x0 wax0 wax2 d2x2 d4x0 d5x0 d6x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 31 ζ h.q.hc h.q.he.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 re hk g0x0 wax0 wax2 d2x2 d3x0 d5x0 d6x0)
        ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
         ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d5x1 d6x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 30 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pos uk ur hk g0x0 wax0 wax2 d2x2 d3x0 d5x0 d5x2 d6x1)
      ·have vr:=hv d3x0
       rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 31 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 hs g0x0 wax0 wax2 d0x0 d2x2 d3x0 d3x5 d4x0)
       ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 3 h.q.he.2 vr d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 0 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 hs g0x0 wax0 wax2 d2x2 d3x0 d3x5 d5x0)
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk19 4 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hs hL lmu2 g0x0 y2 y d0x0 d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk19 5 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hs lmu2 lmu g0x0 y2 y d0x0 d1x0)
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk19 6 ζ h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut av cm hs lmu g0x0 y2 y d0x0 d1x0 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk18 12 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm hs lmu2 g0x0 y2 y d0x0 d1x0 d2x0)
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk19 7 ζ h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un av ue cm hs rv lmu g0x0 y2 y d1x1 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk18 13 ζ h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos ut uv ue cm hs rv g0x0 y2 y d1x0 d1x1 d2x0)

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
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk6 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 0 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg la hw high.eq wax0 wax1 wax2 d0x2)
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (28) with d2x0|d2x0
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1 d0x1 d1x0 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1 d0x1 d1x0 d2x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos um uv hg high.eq wax0 wax1 d0x1 d1x1 d1x2)
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 4 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg la high.eq wax0 wax1 wax3 d0x3)
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax2 d0x2 d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos um uv hg high.eq wax0 wax2 d0x2 d1x1 d1x2)
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 7 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d2x1)
    ·rcases splitGap53 h.q.hp (by decide) (20) with d2x0|d2x0
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d2x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 p (158) with d4x0|d4x0
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 8 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x3 d4x0)
       ·rcases step53 a (0) with d5x0|d5x0
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 9 ζ h.q.hc h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x3 d2x0 d3x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 10 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x2 d3x0 d4x0 d5x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 11 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d1x3 d3x0 d3x1 d3x5)
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 b (0) with d3x0|d3x0
      ·rcases step53 i (0) with d4x0|d4x0
       ·rcases step53 k (53) with d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk6 5 lm high.eq g0x0 wax0 d1x1 d2x0 d4x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 12 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x3 d2x0 d3x0 d5x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 4 h.q.he.2 d1x1 d2x0 d4x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 0 h.q.he.2 h.bi d1x1 d2x0 d3x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 1 h.q.he.2 h.q.hi high.w2 d1x2 d2x0 d2x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 13 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x3)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 13 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x3)
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax0 y7 d1x1 d2x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x2 d0x3 d1x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 16 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.cz ut ie lm high.eq high.w2 high.w5 g0x0 wax0 y7 d0x0 d0x3 d1x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 17 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 17 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1)
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 18 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax1 ge8 d1x1 d2x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 19 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x2 d0x3 d1x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 20 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz ut lm high.eq high.w2 high.w5 g0x0 wax1 ge8 d0x0 d0x3 d1x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 21 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 22 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 23 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq g0x0 g0x1 y y2 d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 24 ζ h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq g0x0 g0x1 y y2 d1x0 d1x1)
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 25 ζ h.q.hL h.q.he.2 h.q.ha h.bi h.cz h.pay.pos h.pay.floor av lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d3x1)
     ·rcases step53 p (53) with d3x0|d3x0
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 26 ζ h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz ut high.eq g0x0 g0x1 y y2 d1x0 d2x0 d2x1 d2x2 d2x3 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 27 ζ h.q.hL h.q.he.2 h.q.ha h.bi h.cz ut lm high.w2 g0x0 g0x1 y y2 d0x0 d1x0 d2x0 d2x2 d3x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 28 ζ h.q.hL h.q.he.2 h.q.ha h.bi h.cz ut lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d2x0 d2x1 d2x3)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 29 ζ h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 g0x1 y y2 d1x0 d2x0 d2x1 d2x3)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 29 ζ h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 g0x1 y y2 d1x0 d2x0 d2x1 d2x3)
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 30 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y y2 d0x0 d0x1 d0x5 d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 31 ζ h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y y2 d0x0 d0x1 d0x5 d1x0 d1x1)
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d0x4 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 0 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 g0x1 y y2 d0x0 d0x1 d0x5 d1x0 d2x3)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 2 h.q.he.2 h.q.hi high.w2 d0x0 d0x1 d2x2)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 3 ie high.w2 d0x0 d0x1 d2x1)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 3 ie high.w2 d0x0 d0x1 d2x1)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 1 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq g0x0 g0x1 y y2 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 2 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut av lm la high.eq g0x0 g0x1 y y2 d0x0 d0x1)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 3 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor ut av lm high.eq high.w2 g0x0 g0x1 y y2 d0x0)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 4 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos ut av lm la high.eq high.w2 g0x0 g0x1 y y2)
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
