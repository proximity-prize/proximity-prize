import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
section _FQCerts
set_option linter.all false
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
open ProximityPrize.SubmissionBinaryLower
private noncomputable def _fqr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1605016368 (.sub (.v 0) (.v 1))) (.mul 1216364328 (.v 1))) (.mul (-1615945489) (.v 2))) (.mul 320828657 (.v 3))) (.mul 999914474 (.sub (.v 4) (.v 5)))) (.mul (-1320727132) (.v 6))) (.mul (-258686936) (.sub (.v 7) (.v 5)))) (.mul 44459767 (.v 8))) (.mul 28754150 (.v 9))) (.mul 60584976 (.v 10))) (.mul 100 (.v 11))) (.mul 49234664 (.v 12))) (.mul 28556658 (.v 13))) (.mul 12405517 (.v 14))) (.k 0)
private noncomputable def _fqr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def _fqr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def _fqr3:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def _fqr4:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def _fqr5:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def _fqr6:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def _fqr7:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def _fqr8:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def _fqr9:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def _fqr10:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def _fqr11:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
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
private noncomputable def _fqr43:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def _fqr44:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 7)))))
private noncomputable def _fqr45:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def _fqr46:FQ.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul 12 (.v 7))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def _fqr47:FQ.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul 20 (.v 7))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def _fqr48:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def _fqr49:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.v 15) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def _fqr50:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def _fqr51:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def _fqr52:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 7)))))
private noncomputable def _fqr53:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def _fqr54:FQ.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul 12 (.v 7))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def _fqr55:FQ.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul 20 (.v 7))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def _fqr56:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.v 15) (.mul 3 (.sub (.k 1) (.v 6)))) (.v 6)) (.mul 4 (.v 7)))))
private noncomputable def _fqr57:FQ.R:=.le (.v 15) (.mul 2 (.v 4))
private noncomputable def _fqr58:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def _fqr59:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 15)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def _fqr60:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def _fqr61:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.v 15) (.mul 3 (.sub (.k 1) (.v 6)))) (.v 6)) (.mul 4 (.v 7)))))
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
private noncomputable def _fqr91:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def _fqr92:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def _fqr93:FQ.R:=.le (.mul (-2) (.k 64)) (.v 14)
private noncomputable def _fqr94:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 64))
private noncomputable def _fqr95:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def _fqr96:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def _fqr97:FQ.R:=.le (.neg (.v 2)) (.v 4)
private noncomputable def _fqr98:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 4)) (.mul 4 (.v 5))) (.k 34)) (.mul 31 (.v 2))) (.v 3)) (.v 0)) (.v 6)
private noncomputable def _fqr99:FQ.R:=.le (.sub (.v 7) (.v 0)) (.mul 2 (.k 63))
private noncomputable def _fqr100:FQ.R:=.le (.v 6) (.k 2509)
private noncomputable def _fqr101:FQ.R:=.le (.mul 4 (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul 64 (.neg (.k 49)))
private noncomputable def _fqr102:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1605016368 (.sub (.v 0) (.v 1))) (.mul 1216364328 (.v 1))) (.mul (-1615945489) (.v 2))) (.mul 320828657 (.v 3))) (.mul 999914474 (.sub (.v 4) (.v 5)))) (.mul (-1320727132) (.v 6))) (.mul (-258686936) (.sub (.v 7) (.v 5)))) (.mul 44459767 (.v 8))) (.mul 1288935010 (.v 6))) (.mul 28754150 (.v 9))) (.mul 60584976 (.v 10))) (.mul (-528375681) (.v 11))) (.mul 100 (.v 12))) (.mul 49234664 (.v 13))) (.mul 28556658 (.v 14))) (.mul 12405517 (.v 15))) (.k 0)
private noncomputable def _fqr103:FQ.R:=.le (.neg (.k 64)) (.v 13)
private noncomputable def _fqr104:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def _fqr105:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def _fqr106:FQ.R:=.le (.sub (.v 11) (.k 64)) (.v 8)
private noncomputable def _fqr107:FQ.R:=.le (.add (.mul (-12) (.k 64)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def _fqr108:FQ.R:=.le (.sub (.mul 2 (.v 11)) (.v 0)) (.v 4)
private noncomputable def _fqr109:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def _fqr110:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 63))
private noncomputable def _fqr111:FQ.R:=.le (.mul 64 (.add (.neg (.k 49)) (.k 1))) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr112:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def _fqr113:FQ.R:=.le (.add (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.k 66)) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def _fqr114:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 64 (.neg (.k 49)))
private noncomputable def _fqr115:FQ.R:=.le (.v 7) (.neg (.k 646))
private noncomputable def _fqr116:FQ.R:=.le (.neg (.v 2)) (.v 3)
private noncomputable def _fqr117:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul 2 (.k 63))
private noncomputable def _fqr118:FQ.R:=.le (.add (.neg (.k 646)) (.k 1)) (.v 5)
private noncomputable def _fqr119:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 64 (.neg (.k 49)))
private noncomputable def _fqr120:FQ.R:=.le (.add (.k 2509) (.k 1)) (.v 9)
private noncomputable def _fqr121:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 16)
private noncomputable def _fqr122:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def _fqr123:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def _fqr124:FQ.R:=.le (.mul 2 (.add (.k 63) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def _fqr125:FQ.R:=.eq (.v 11) (.k 64)
private noncomputable def _fqr126:FQ.R:=.eq (.v 11) (.mul 2 (.k 64))
private noncomputable def _fqr127:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def _fqr128:FQ.R:=.eq (.v 11) (.mul 3 (.k 64))
private noncomputable def _fqr129:FQ.R:=.le (.mul 2 (.v 11)) (.mul 3 (.v 8))
private noncomputable def _fqr130:FQ.R:=.le (.mul 4 (.k 64)) (.v 11)
private noncomputable def _fqr131:FQ.R:=.le (.mul 4 (.k 64)) (.v 8)
private noncomputable def _fqr132:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def _fqr133:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr134:FQ.R:=.le (.mul (-6) (.k 64)) (.v 15)
private noncomputable def _fqr135:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def _fqr136:FQ.R:=.le (.add (.mul 2 (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def _fqr137:FQ.R:=.le (.mul (-12) (.k 64)) (.v 14)
private noncomputable def _fqr138:FQ.R:=.le (.mul 2 (.k 64)) (.v 0)
private noncomputable def _fqr139:FQ.R:=.eq (.v 0) (.k 64)
private noncomputable def _fqr140:FQ.R:=.le (.mul 2 (.k 64)) (.v 11)
private noncomputable def _fqr141:FQ.R:=.le (.mul 2 (.k 64)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def _fqr142:FQ.R:=.le (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 64)
private noncomputable def _fqr143:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def _fqr144:FQ.R:=.le (.add (.k 64) (.v 6)) (.v 4)
private noncomputable def _fqr145:FQ.R:=.le (.mul 2 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr146:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 64))) (.v 14)
private noncomputable def _fqr147:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 2 (.k 64))
private noncomputable def _fqr148:FQ.R:=.le (.mul 3 (.k 64)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def _fqr149:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def _fqr150:FQ.R:=.le (.mul 5 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr151:FQ.R:=.le (.mul (-4) (.k 64)) (.v 14)
private noncomputable def _fqr152:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr153:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def _fqr154:FQ.R:=.le (.mul (-5) (.k 64)) (.v 14)
private noncomputable def _fqr155:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def _fqr156:FQ.R:=.le (.v 17) (.k 64)
private noncomputable def _fqr157:FQ.R:=.le (.mul (-4) (.k 64)) (.v 15)
private noncomputable def _fqr158:FQ.R:=.le (.v 16) (.k 64)
private noncomputable def _fqr159:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def _fqr160:FQ.R:=.le (.k 64) (.v 0)
private noncomputable def _fqr161:FQ.R:=.le (.mul 4 (.v 0)) (.v 1)
private noncomputable def _fqr162:FQ.R:=.le (.v 1) (.k 64)
private noncomputable def _fqr163:FQ.R:=.le (.mul 2 (.k 64)) (.v 13)
private noncomputable def _fqr164:FQ.R:=.le (.mul 2 (.k 64)) (.v 14)
private noncomputable def _fqr165:FQ.R:=.le (.v 17) (.mul 2 (.k 64))
private noncomputable def _fqr166:FQ.R:=.le (.mul 0 (.k 64)) (.v 15)
private noncomputable def _fqr167:FQ.R:=.le (.v 16) (.mul 2 (.k 64))
private noncomputable def _fqr168:FQ.R:=.le (.v 1) (.mul 2 (.k 64))
private noncomputable def _fqr169:FQ.R:=.le (.mul 9 (.k 64)) (.v 14)
private noncomputable def _fqr170:FQ.R:=.le (.v 17) (.mul 3 (.k 64))
private noncomputable def _fqr171:FQ.R:=.le (.v 16) (.sub (.mul 4 (.v 11)) (.k 64))
private noncomputable def _fqr172:FQ.R:=.le (.v 1) (.mul 3 (.k 64))
private noncomputable def _fqr173:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def _fqr174:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def _fqr175:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def _fqr176:FQ.R:=.le (.sub (.v 17) (.k 64)) (.v 13)
private noncomputable def _fqr177:FQ.R:=.le (.mul 6 (.k 64)) (.v 15)
private noncomputable def _fqr178:FQ.R:=.le (.mul 4 (.k 64)) (.v 13)
private noncomputable def _fqr179:FQ.R:=.le (.add (.mul (-2) (.k 64)) (.mul 2 (.v 17))) (.v 15)
private noncomputable def _fqr180:FQ.R:=.le (.add (.mul (-3) (.k 64)) (.mul 3 (.v 18))) (.v 14)
private noncomputable def _fqr181:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def _fqr182:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def _fqr183:FQ.R:=.le (.sub (.v 18) (.k 64)) (.v 13)
private noncomputable def _fqr184:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def _fqr185:FQ.R:=.le (.sub (.v 16) (.k 64)) (.v 13)
private noncomputable def _fqr186:FQ.R:=.le (.add (.mul (-2) (.k 64)) (.mul 2 (.v 16))) (.v 15)
private noncomputable def _fqr187:FQ.R:=.le (.add (.mul (-3) (.k 64)) (.mul 3 (.v 17))) (.v 14)
private noncomputable def _fqr188:FQ.R:=.le (.add (.mul (-2) (.k 64)) (.mul 2 (.v 18))) (.v 15)
private noncomputable def _fqr189:FQ.R:=.le (.mul 4 (.v 11)) (.v 18)
private noncomputable def _fqr190:FQ.R:=.le (.mul 4 (.v 11)) (.v 13)
private noncomputable def _fqr191:FQ.R:=.le (.mul 4 (.v 11)) (.v 16)
private noncomputable def _fqr192:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def _fqr193:FQ.R:=.le (.add (.sub (.mul 4 (.v 0)) (.mul 3 (.v 1))) (.v 3)) (.sub (.mul 2 (.v 4)) (.v 5))
private noncomputable def _fqr194:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def _fqr195:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def _fqr196:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 2)) (.v 7))
private noncomputable def _fqr197:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul 0 (.k 64))
private noncomputable def _fqr198:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul 1 (.k 64))
private noncomputable def _fqr199:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def _fqr200:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def _fqr201:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 11)) (.v 16)) (.v 4))
private noncomputable def _fqr202:FQ.R:=.le (.mul (-9) (.k 64)) (.v 14)
private noncomputable def _fqr203:FQ.R:=.le (.v 7) (.k 70)
private noncomputable def _fqr204:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 64))
private noncomputable def _fqr205:FQ.R:=.le (.add (.k 70) (.k 1)) (.v 7)
private noncomputable def _fqr206:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 64))
private noncomputable def _fqr207:FQ.R:=.le (.mul (-2) (.k 64)) (.v 15)
private noncomputable def _fqr208:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul 5 (.k 64))
private noncomputable def _fqr209:FQ.R:=.le (.v 7) (.k 44)
private noncomputable def _fqr210:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 64))
private noncomputable def _fqr211:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 22))
private noncomputable def _fqr212:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 4)
private noncomputable def _fqr213:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def _fqr214:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 11)))) (.add (.mul 3 (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def _fqr215:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def _fqr216:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 64))
private noncomputable def _fqr217:FQ.R:=.le (.mul (-3) (.k 64)) (.v 15)
private noncomputable def _fqr218:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 4 (.v 10))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 9)
private noncomputable def _fqr219:FQ.R:=.le (.k 64) (.v 4)
private noncomputable def _fqr220:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 5)) (.mul 2 (.v 4)))) (.add (.mul 3 (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def _fqr221:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul 2 (.k 20))
private noncomputable def _fqr222:FQ.R:=.le (.k 64) (.v 1)
private noncomputable def _fqr223:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 1)) (.v 0)) (.v 3))
private noncomputable def _fqr224:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 3)) (.v 2)) (.v 4)) (.v 0))
private noncomputable def _fqr225:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def _fqr226:FQ.R:=.le (.v 3) (.k 42)
private noncomputable def _fqr227:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 0)
private noncomputable def _fqr228:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def _fqr229:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 21))
private noncomputable def _fqr230:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def _fqr231:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 9))
private noncomputable def _fqr232:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def _fqr233:FQ.R:=.le (.v 9) (.k 158)
private noncomputable def _fqr234:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def _fqr235:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 4)
private noncomputable def _fqr236:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def _fqr237:FQ.R:=.le (.add (.k 158) (.k 1)) (.v 9)
private noncomputable def _fqr238:FQ.R:=.le (.v 3) (.k 53)
private noncomputable def _fqr239:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 3)
private noncomputable def _fqr240:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def _fqr241:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 0)) (.mul 2 (.v 1)))) (.add (.mul 3 (.sub (.v 2) (.v 3))) (.v 4))
private noncomputable def _fqr242:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 1)) (.v 2)) (.v 0))
private noncomputable def _fqr243:FQ.R:=.eq (.v 1) (.k 64)
private noncomputable def _fqr244:FQ.R:=.eq (.mul 4 (.add (.sub (.v 6) (.v 0)) (.v 5))) (.mul 6 (.k 64))
private noncomputable def _fqr245:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 7)) (.mul 2 (.v 3)))
private noncomputable def _fqr246:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def _fqr247:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def _fqr248:FQ.R:=.le (.v 6) (.k 53)
private noncomputable def _fqr249:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def _fqr250:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 0)) (.v 1)) (.mul 2 (.v 2)))
private noncomputable def _fqr251:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def _fqr252:FQ.R:=.le (.v 1) (.v 2)
private noncomputable def _fqr253:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 0)) (.v 3)) (.mul 2 (.v 2)))
private noncomputable def _fqr254:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def _fqr255:FQ.R:=.le (.v 2) (.sub (.add (.mul 2 (.v 3)) (.v 1)) (.mul 4 (.v 4)))
private noncomputable def _fqr256:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul 3 (.v 0)) (.v 4)) (.mul 2 (.v 1)))
private noncomputable def _fqr257:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def _fqr258:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def _fqr259:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def _fqr260:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def _fqr261:FQ.R:=.le (.mul (-8) (.k 64)) (.v 14)
private noncomputable def _fqr262:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 11)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def _fqr263:FQ.R:=.le (.mul 8 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr264:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 64))
private noncomputable def _fqr265:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 64))
private noncomputable def _fqr266:FQ.R:=.le (.mul 11 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr267:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def _fqr268:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 2)
private noncomputable def _fqr269:FQ.R:=.le (.v 3) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def _fqr270:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def _fqr271:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 3)) (.k 1)) (.v 2)) (.v 5)) (.k 0)
private noncomputable def _fqr272:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 64))
private noncomputable def _fqr273:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 64))
private noncomputable def _fqr274:FQ.R:=.le (.mul 17 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr275:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1836495974 (.sub (.v 0) (.v 1))) (.mul 1832705402 (.v 1))) (.mul (-1721865895) (.v 2))) (.mul 610809257 (.v 3))) (.mul 811668088 (.sub (.v 4) (.v 5)))) (.mul (-1422461345) (.v 6))) (.mul (-154159784) (.sub (.v 7) (.v 5)))) (.mul 198745090 (.v 8))) (.mul 25879235 (.v 9))) (.mul 36625397 (.v 10))) (.mul 115735026 (.v 11))) (.mul 53242838 (.v 12))) (.mul 45320648 (.v 13))) (.mul 6569672 (.v 14))) (.mul 19289154 (.v 15))) (.k 0)
private noncomputable def _fqr276:FQ.R:=.le (.k 32) (.v 11)
private noncomputable def _fqr277:FQ.R:=.le (.mul (-6) (.k 32)) (.v 15)
private noncomputable def _fqr278:FQ.R:=.le (.neg (.k 32)) (.v 12)
private noncomputable def _fqr279:FQ.R:=.le (.mul (-2) (.k 32)) (.v 13)
private noncomputable def _fqr280:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 32)
private noncomputable def _fqr281:FQ.R:=.le (.mul (-4) (.k 32)) (.v 14)
private noncomputable def _fqr282:FQ.R:=.le (.mul (-4) (.k 32)) (.v 15)
private noncomputable def _fqr283:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def _fqr284:FQ.R:=.le (.v 16) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def _fqr285:FQ.R:=.le (.v 3) (.sub (.v 16) (.mul 2 (.v 7)))
private noncomputable def _fqr286:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def _fqr287:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.v 16) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def _fqr288:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 16))
private noncomputable def _fqr289:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 16))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 16))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def _fqr290:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def _fqr291:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 7)))))
private noncomputable def _fqr292:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 16))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 16)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def _fqr293:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 16))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def _fqr294:FQ.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 16)) (.mul 12 (.v 7))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def _fqr295:FQ.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 16)) (.mul 20 (.v 7))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def _fqr296:FQ.R:=.le (.add (.v 1) (.v 2)) (.k 1)
private noncomputable def _fqr297:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.k 32)
private noncomputable def _fqr298:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul 31 (.v 1))) (.k 1))
private noncomputable def _fqr299:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 5))) (.mul 2 (.v 6))
private noncomputable def _fqr300:FQ.R:=.le (.v 16) (.mul 2 (.v 4))
private noncomputable def _fqr301:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 16))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 16)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def _fqr302:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 16))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def _fqr303:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 32))
private noncomputable def _fqr304:FQ.R:=.le (.mul (-8) (.k 32)) (.v 14)
private noncomputable def _fqr305:FQ.R:=.le (.mul 3 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr306:FQ.R:=.le (.mul (-12) (.k 32)) (.v 14)
private noncomputable def _fqr307:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def _fqr308:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def _fqr309:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 32))
private noncomputable def _fqr310:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul 2 (.k 3))
private noncomputable def _fqr311:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def _fqr312:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 0))
private noncomputable def _fqr313:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def _fqr314:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 32))
private noncomputable def _fqr315:FQ.R:=.le (.neg (.k 32)) (.v 13)
private noncomputable def _fqr316:FQ.R:=.le (.mul 2 (.add (.k 3) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def _fqr317:FQ.R:=.le (.mul 4 (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def _fqr318:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 32))
private noncomputable def _fqr319:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def _fqr320:FQ.R:=.le (.v 4) (.k 8)
private noncomputable def _fqr321:FQ.R:=.le (.v 16) (.add (.k 1) (.sub (.v 16) (.v 17)))
private noncomputable def _fqr322:FQ.R:=.le (.sub (.v 16) (.v 17)) (.mul 2 (.k 0))
private noncomputable def _fqr323:FQ.R:=.le (.add (.k 8) (.k 1)) (.v 4)
private noncomputable def _fqr324:FQ.R:=.le (.add (.sub (.v 16) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def _fqr325:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def _fqr326:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def _fqr327:FQ.R:=.le (.v 10) (.k 10)
private noncomputable def _fqr328:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 1)
private noncomputable def _fqr329:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 2))
private noncomputable def _fqr330:FQ.R:=.le (.mul 4 (.add (.k 2) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def _fqr331:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 32))
private noncomputable def _fqr332:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def _fqr333:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1836495974 (.sub (.v 0) (.v 1))) (.mul 1832705402 (.v 1))) (.mul (-1721865895) (.v 2))) (.mul 610809257 (.v 3))) (.mul 811668088 (.sub (.v 4) (.v 5)))) (.mul (-1422461345) (.v 6))) (.mul (-154159784) (.sub (.v 7) (.v 5)))) (.mul 198745090 (.v 8))) (.mul 1657170724 (.v 6))) (.mul 25879235 (.v 9))) (.mul 36625397 (.v 10))) (.mul (-697391661) (.v 11))) (.mul 115735026 (.v 12))) (.mul 53242838 (.v 13))) (.mul 45320648 (.v 14))) (.mul 6569672 (.v 15))) (.mul 19289154 (.v 16))) (.k 0)
private noncomputable def _fqr334:FQ.R:=.le (.mul (-2) (.k 32)) (.v 14)
private noncomputable def _fqr335:FQ.R:=.le (.sub (.v 11) (.k 32)) (.v 8)
private noncomputable def _fqr336:FQ.R:=.le (.add (.mul (-12) (.k 32)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def _fqr337:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 16)
private noncomputable def _fqr338:FQ.R:=.le (.mul (-6) (.k 32)) (.v 16)
private noncomputable def _fqr339:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def _fqr340:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 17)
private noncomputable def _fqr341:FQ.R:=.le (.add (.mul 2 (.v 11)) (.v 17)) (.add (.v 7) (.v 4))
private noncomputable def _fqr342:FQ.R:=.le (.mul (-12) (.k 32)) (.v 15)
private noncomputable def _fqr343:FQ.R:=.le (.mul 2 (.k 32)) (.v 0)
private noncomputable def _fqr344:FQ.R:=.eq (.v 0) (.k 32)
private noncomputable def _fqr345:FQ.R:=.le (.mul 2 (.k 32)) (.v 11)
private noncomputable def _fqr346:FQ.R:=.eq (.v 11) (.mul 3 (.k 32))
private noncomputable def _fqr347:FQ.R:=.le (.mul 4 (.k 32)) (.v 11)
private noncomputable def _fqr348:FQ.R:=.le (.mul 4 (.k 32)) (.v 8)
private noncomputable def _fqr349:FQ.R:=.le (.mul 2 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr350:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 32))) (.v 15)
private noncomputable def _fqr351:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def _fqr352:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 17)) (.v 6)) (.v 9)
private noncomputable def _fqr353:FQ.R:=.le (.add (.k 32) (.v 6)) (.v 4)
private noncomputable def _fqr354:FQ.R:=.le (.mul 5 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr355:FQ.R:=.le (.mul 7 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr356:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def _fqr357:FQ.R:=.le (.neg (.k 32)) (.v 14)
private noncomputable def _fqr358:FQ.R:=.le (.mul (-5) (.k 32)) (.v 15)
private noncomputable def _fqr359:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 17) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def _fqr360:FQ.R:=.le (.v 18) (.k 32)
private noncomputable def _fqr361:FQ.R:=.le (.mul (-2) (.k 32)) (.v 16)
private noncomputable def _fqr362:FQ.R:=.le (.v 17) (.k 32)
private noncomputable def _fqr363:FQ.R:=.le (.mul 2 (.k 32)) (.v 13)
private noncomputable def _fqr364:FQ.R:=.le (.mul 2 (.k 32)) (.v 15)
private noncomputable def _fqr365:FQ.R:=.le (.v 18) (.mul 2 (.k 32))
private noncomputable def _fqr366:FQ.R:=.le (.mul 0 (.k 32)) (.v 16)
private noncomputable def _fqr367:FQ.R:=.le (.v 17) (.mul 2 (.k 32))
private noncomputable def _fqr368:FQ.R:=.le (.k 32) (.v 14)
private noncomputable def _fqr369:FQ.R:=.le (.mul 9 (.k 32)) (.v 15)
private noncomputable def _fqr370:FQ.R:=.le (.v 18) (.mul 3 (.k 32))
private noncomputable def _fqr371:FQ.R:=.le (.mul 3 (.k 32)) (.v 16)
private noncomputable def _fqr372:FQ.R:=.le (.v 17) (.mul 3 (.k 32))
private noncomputable def _fqr373:FQ.R:=.le (.sub (.v 18) (.k 32)) (.v 13)
private noncomputable def _fqr374:FQ.R:=.le (.sub (.v 18) (.mul 2 (.k 32))) (.v 14)
private noncomputable def _fqr375:FQ.R:=.le (.mul 15 (.k 32)) (.v 16)
private noncomputable def _fqr376:FQ.R:=.eq (.v 11) (.k 32)
private noncomputable def _fqr377:FQ.R:=.le (.mul 4 (.k 32)) (.v 13)
private noncomputable def _fqr378:FQ.R:=.le (.mul 3 (.k 32)) (.v 14)
private noncomputable def _fqr379:FQ.R:=.le (.add (.mul (-4) (.k 32)) (.mul 2 (.v 18))) (.v 16)
private noncomputable def _fqr380:FQ.R:=.le (.add (.mul (-3) (.k 32)) (.mul 3 (.v 19))) (.v 15)
private noncomputable def _fqr381:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 17) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 19)
private noncomputable def _fqr382:FQ.R:=.le (.sub (.v 19) (.mul 2 (.k 32))) (.v 14)
private noncomputable def _fqr383:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 19)
private noncomputable def _fqr384:FQ.R:=.le (.add (.mul (-4) (.k 32)) (.mul 2 (.v 19))) (.v 16)
private noncomputable def _fqr385:FQ.R:=.le (.add (.mul (-3) (.k 32)) (.mul 3 (.v 18))) (.v 15)
private noncomputable def _fqr386:FQ.R:=.le (.sub (.v 17) (.k 32)) (.v 13)
private noncomputable def _fqr387:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 32))) (.v 14)
private noncomputable def _fqr388:FQ.R:=.le (.add (.mul (-4) (.k 32)) (.mul 2 (.v 17))) (.v 16)
private noncomputable def _fqr389:FQ.R:=.le (.v 17) (.sub (.mul 4 (.v 11)) (.k 32))
private noncomputable def _fqr390:FQ.R:=.le (.mul 4 (.v 11)) (.v 17)
private noncomputable def _fqr391:FQ.R:=.le (.k 32) (.v 6)
private noncomputable def _fqr392:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul 0 (.k 32))
private noncomputable def _fqr393:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul 1 (.k 32))
private noncomputable def _fqr394:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 11)) (.v 17)) (.v 4))
private noncomputable def _fqr395:FQ.R:=.le (.mul (-9) (.k 32)) (.v 15)
private noncomputable def _fqr396:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 32))
private noncomputable def _fqr397:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 32))
private noncomputable def _fqr398:FQ.R:=.le (.mul (-3) (.k 32)) (.v 15)
private noncomputable def _fqr399:FQ.R:=.le (.add (.sub (.mul 4 (.v 1)) (.mul 3 (.v 2))) (.v 4)) (.sub (.mul 2 (.v 5)) (.v 6))
private noncomputable def _fqr400:FQ.R:=.le (.k 32) (.v 7)
private noncomputable def _fqr401:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 7)) (.v 3)) (.v 8))
private noncomputable def _fqr402:FQ.R:=.eq (.mul 4 (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul 5 (.k 32))
private noncomputable def _fqr403:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul 2 (.k 10))
private noncomputable def _fqr404:FQ.R:=.le (.add (.sub (.mul 4 (.v 0)) (.mul 3 (.v 3))) (.v 2)) (.sub (.mul 2 (.v 4)) (.v 5))
private noncomputable def _fqr405:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 7)
private noncomputable def _fqr406:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 1)) (.v 8))
private noncomputable def _fqr407:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul 5 (.k 32))
private noncomputable def _fqr408:FQ.R:=.le (.v 8) (.k 22)
private noncomputable def _fqr409:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 8) (.v 7))
private noncomputable def _fqr410:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 17)) (.v 0))
private noncomputable def _fqr411:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 32))
private noncomputable def _fqr412:FQ.R:=.le (.mul 0 (.k 32)) (.v 15)
private noncomputable def _fqr413:FQ.R:=.le (.add (.k 22) (.k 1)) (.v 4)
private noncomputable def _fqr414:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 11))
private noncomputable def _fqr415:FQ.R:=.le (.mul 2 (.add (.k 11) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def _fqr416:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def _fqr417:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def _fqr418:FQ.R:=.le (.k 3) (.v 17)
private noncomputable def _fqr419:FQ.R:=.eq (.v 17) (.k 1)
private noncomputable def _fqr420:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 11)))) (.add (.mul 3 (.sub (.v 17) (.v 0))) (.v 6))
private noncomputable def _fqr421:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 32))
private noncomputable def _fqr422:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 17)) (.v 6))) (.mul 4 (.v 10))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 9)
private noncomputable def _fqr423:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 10))
private noncomputable def _fqr424:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 4)) (.v 5)) (.v 6))
private noncomputable def _fqr425:FQ.R:=.eq (.v 4) (.k 32)
private noncomputable def _fqr426:FQ.R:=.eq (.mul 4 (.add (.sub (.v 7) (.v 6)) (.v 3))) (.mul 6 (.k 32))
private noncomputable def _fqr427:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 7)) (.mul 4 (.v 3))) (.v 5)) (.v 0))) (.mul 4 (.v 8))) (.mul 10 (.v 2))) (.mul 48 (.v 1))) (.k 28)) (.v 9)
private noncomputable def _fqr428:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 6) (.v 0))
private noncomputable def _fqr429:FQ.R:=.le (.sub (.v 8) (.mul 2 (.v 2))) (.mul 4 (.k 10))
private noncomputable def _fqr430:FQ.R:=.le (.v 9) (.k 18)
private noncomputable def _fqr431:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def _fqr432:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 0)
private noncomputable def _fqr433:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def _fqr434:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 3)
private noncomputable def _fqr435:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 6) (.v 2))) (.v 3))
private noncomputable def _fqr436:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 5)) (.v 6)) (.v 4))
private noncomputable def _fqr437:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 5)) (.mul 4 (.v 4))) (.mul 2 (.v 3))) (.mul 5 (.v 2))) (.k 2))
private noncomputable def _fqr438:FQ.R:=.eq (.v 5) (.k 32)
private noncomputable def _fqr439:FQ.R:=.eq (.mul 4 (.add (.sub (.v 8) (.v 4)) (.v 7))) (.mul 6 (.k 32))
private noncomputable def _fqr440:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 8)) (.mul 4 (.v 7))) (.v 6)) (.v 3))) (.mul 4 (.v 9))) (.mul 10 (.v 1))) (.mul 48 (.v 2))) (.k 28)) (.v 10)
private noncomputable def _fqr441:FQ.R:=.le (.sub (.v 9) (.mul 2 (.v 1))) (.mul 4 (.k 10))
private noncomputable def _fqr442:FQ.R:=.le (.v 10) (.k 18)
private noncomputable def _fqr443:FQ.R:=.le (.v 8) (.k 26)
private noncomputable def _fqr444:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 10))
private noncomputable def _fqr445:FQ.R:=.le (.add (.k 26) (.k 1)) (.v 3)
private noncomputable def _fqr446:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def _fqr447:FQ.R:=.le (.v 3) (.k 26)
private noncomputable def _fqr448:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 11))
private noncomputable def _fqr449:FQ.R:=.le (.v 1) (.k 46)
private noncomputable def _fqr450:FQ.R:=.le (.mul 4 (.add (.k 11) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def _fqr451:FQ.R:=.le (.add (.k 46) (.k 1)) (.v 1)
private noncomputable def _fqr452:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 11))
private noncomputable def _fqr453:FQ.R:=.le (.mul 4 (.add (.k 11) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def _fqr454:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 6)) (.v 3)) (.v 0)) (.v 5))
private noncomputable def _fqr455:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 7)) (.mul 4 (.v 3))) (.v 5)) (.v 0))) (.mul 15 (.v 0))) (.mul 42 (.v 2))) (.k 31)) (.mul 15 (.v 5))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 6)) (.v 3)) (.k 1)) (.v 0)) (.v 5)))) (.mul 2 (.v 8))
private noncomputable def _fqr456:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul 2 (.k 10))
private noncomputable def _fqr457:FQ.R:=.le (.v 8) (.k 53)
private noncomputable def _fqr458:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 9)
private noncomputable def _fqr459:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 17))
private noncomputable def _fqr460:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 17)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 17))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)))) (.mul 2 (.v 9))
private noncomputable def _fqr461:FQ.R:=.le (.k 32) (.v 2)
private noncomputable def _fqr462:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 2)))) (.add (.mul 3 (.sub (.v 1) (.v 4))) (.v 0))
private noncomputable def _fqr463:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 0)) (.v 5)) (.mul 2 (.v 4)))
private noncomputable def _fqr464:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul 2 (.k 10))
private noncomputable def _fqr465:FQ.R:=.eq (.v 1) (.sub (.add (.mul 2 (.v 2)) (.v 3)) (.v 4))
private noncomputable def _fqr466:FQ.R:=.eq (.v 2) (.k 32)
private noncomputable def _fqr467:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 5)) (.mul 2 (.v 0)))
private noncomputable def _fqr468:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 1)) (.k 1)) (.v 6)) (.v 3)) (.sub (.add (.mul 3 (.v 6)) (.v 5)) (.mul 2 (.v 0)))
private noncomputable def _fqr469:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def _fqr470:FQ.R:=.le (.k 2) (.v 17)
private noncomputable def _fqr471:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17))
private noncomputable def _fqr472:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 17)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 17))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)))) (.mul 2 (.v 9))
private noncomputable def _fqr473:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 17)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 17))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def _fqr474:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)) (.k 0)
private noncomputable def _fqr475:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 17)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def _fqr476:FQ.R:=.le (.mul (-8) (.k 32)) (.v 15)
private noncomputable def _fqr477:FQ.R:=.le (.mul 8 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr478:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 17)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 17))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def _fqr479:FQ.R:=.eq (.v 11) (.mul 2 (.k 32))
private noncomputable def _fqr480:FQ.R:=.le (.mul (-4) (.k 32)) (.v 16)
private noncomputable def _fqr481:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1832550515 (.sub (.v 0) (.v 1))) (.mul 1834021253 (.v 1))) (.mul (-1723110739) (.v 2))) (.mul 448494558 (.v 3))) (.mul 975007158 (.sub (.v 4) (.v 5)))) (.mul (-1423485716) (.v 6))) (.mul (-309317013) (.sub (.v 7) (.v 5)))) (.mul 72957910 (.v 8))) (.mul 25897860 (.v 9))) (.mul 37233455 (.v 10))) (.mul 100 (.v 11))) (.mul 59455840 (.v 12))) (.mul 17938691 (.v 13))) (.mul 25199420 (.v 14))) (.k 0)
private noncomputable def _fqr482:FQ.R:=.le (.mul 0 (.k 32)) (.v 14)
private noncomputable def _fqr483:FQ.R:=.le (.mul (-4) (.k 32)) (.v 13)
private noncomputable def _fqr484:FQ.R:=.le (.mul (-3) (.k 32)) (.v 14)
private noncomputable def _fqr485:FQ.R:=.le (.mul (-8) (.k 32)) (.v 13)
private noncomputable def _fqr486:FQ.R:=.le (.mul (-6) (.k 32)) (.v 14)
private noncomputable def _fqr487:FQ.R:=.le (.mul (-12) (.k 32)) (.v 13)
private noncomputable def _fqr488:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def _fqr489:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1832550515 (.sub (.v 0) (.v 1))) (.mul 1834021253 (.v 1))) (.mul (-1723110739) (.v 2))) (.mul 448494558 (.v 3))) (.mul 975007158 (.sub (.v 4) (.v 5)))) (.mul (-1423485716) (.v 6))) (.mul (-309317013) (.sub (.v 7) (.v 5)))) (.mul 72957910 (.v 8))) (.mul 2089172861 (.v 6))) (.mul 25897860 (.v 9))) (.mul 37233455 (.v 10))) (.mul (-550462096) (.v 11))) (.mul 100 (.v 12))) (.mul 59455840 (.v 13))) (.mul 17938691 (.v 14))) (.mul 25199420 (.v 15))) (.k 0)
private noncomputable def _fqr490:FQ.R:=.le (.add (.mul (-12) (.k 32)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def _fqr491:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def _fqr492:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 32))) (.v 14)
private noncomputable def _fqr493:FQ.R:=.le (.mul (-5) (.k 32)) (.v 14)
private noncomputable def _fqr494:FQ.R:=.le (.v 16) (.k 32)
private noncomputable def _fqr495:FQ.R:=.le (.mul 2 (.k 32)) (.v 14)
private noncomputable def _fqr496:FQ.R:=.le (.v 16) (.mul 2 (.k 32))
private noncomputable def _fqr497:FQ.R:=.le (.mul 9 (.k 32)) (.v 14)
private noncomputable def _fqr498:FQ.R:=.le (.v 16) (.mul 3 (.k 32))
private noncomputable def _fqr499:FQ.R:=.le (.mul 6 (.k 32)) (.v 15)
private noncomputable def _fqr500:FQ.R:=.le (.add (.mul (-2) (.k 32)) (.mul 2 (.v 17))) (.v 15)
private noncomputable def _fqr501:FQ.R:=.le (.add (.mul (-3) (.k 32)) (.mul 3 (.v 18))) (.v 14)
private noncomputable def _fqr502:FQ.R:=.le (.add (.mul (-2) (.k 32)) (.mul 2 (.v 18))) (.v 15)
private noncomputable def _fqr503:FQ.R:=.le (.add (.mul (-3) (.k 32)) (.mul 3 (.v 17))) (.v 14)
private noncomputable def _fqr504:FQ.R:=.le (.sub (.v 16) (.k 32)) (.v 13)
private noncomputable def _fqr505:FQ.R:=.le (.add (.mul (-2) (.k 32)) (.mul 2 (.v 16))) (.v 15)
private noncomputable def _fqr506:FQ.R:=.le (.mul (-9) (.k 32)) (.v 14)
private noncomputable def _fqr507:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul 3 (.k 32))
private noncomputable def _fqr508:FQ.R:=.le (.v 7) (.k 28)
private noncomputable def _fqr509:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 14))
private noncomputable def _fqr510:FQ.R:=.le (.add (.k 28) (.k 1)) (.v 4)
private noncomputable def _fqr511:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 8))
private noncomputable def _fqr512:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul 3 (.k 32))
private noncomputable def _fqr513:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul 2 (.k 14))
private noncomputable def _fqr514:FQ.R:=.le (.k 3) (.v 7)
private noncomputable def _fqr515:FQ.R:=.le (.mul 2 (.add (.k 14) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def _fqr516:FQ.R:=.le (.add (.sub (.mul 4 (.v 0)) (.mul 3 (.v 2))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 4))
private noncomputable def _fqr517:FQ.R:=.le (.k 32) (.v 5)
private noncomputable def _fqr518:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 6)
private noncomputable def _fqr519:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 5)) (.v 7)) (.v 8))
private noncomputable def _fqr520:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 8)) (.v 4))) (.mul 3 (.k 32))
private noncomputable def _fqr521:FQ.R:=.le (.mul 2 (.add (.k 14) (.k 1))) (.sub (.v 8) (.v 6))
private noncomputable def _fqr522:FQ.R:=.le (.v 8) (.k 30)
private noncomputable def _fqr523:FQ.R:=.le (.add (.k 30) (.k 1)) (.v 4)
private noncomputable def _fqr524:FQ.R:=.le (.mul (-2) (.k 32)) (.v 15)
private noncomputable def _fqr525:FQ.R:=.le (.v 3) (.k 21)
private noncomputable def _fqr526:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 3)
private noncomputable def _fqr527:FQ.R:=.le (.v 9) (.k 79)
private noncomputable def _fqr528:FQ.R:=.le (.add (.k 79) (.k 1)) (.v 9)
private noncomputable def _fqr529:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 32))
private noncomputable def _fqr530:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 32))
private noncomputable def _fqr531:FQ.R:=.le (.mul 11 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr532:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 32))
private noncomputable def _fqr533:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 32))
private noncomputable def _fqr534:FQ.R:=.le (.mul 17 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
@[reducible] private noncomputable def _fqc0:List FQ.C:=[⟨[_fqr29,_fqr30],[1,1]⟩,⟨[_fqr30,_fqr29],[1,1]⟩,⟨[_fqr138,_fqr139],[1,1]⟩,⟨[_fqr343,_fqr344],[1,1]⟩]
private theorem _fqk0:FQ.allOk 1 _fqc0=true:=by decide +kernel
@[reducible] private noncomputable def _fqc1:List FQ.C:=[⟨[_fqr160,_fqr161,_fqr162],[4,1,1]⟩,⟨[_fqr160,_fqr161,_fqr168],[4,1,1]⟩,⟨[_fqr160,_fqr161,_fqr172],[4,1,1]⟩,⟨[_fqr227,_fqr228,_fqr229],[1,1,1]⟩,⟨[_fqr29,_fqr311,_fqr312],[2,1,1]⟩,⟨[_fqr96,_fqr328,_fqr329],[2,1,1]⟩,⟨[_fqr431,_fqr432,_fqr433],[1,1,1]⟩,⟨[_fqr2,_fqr449,_fqr450],[2,1,1]⟩,⟨[_fqr29,_fqr451,_fqr452],[2,1,1]⟩]
private theorem _fqk1:FQ.allOk 2 _fqc1=true:=by decide +kernel
@[reducible] private noncomputable def _fqc2:List FQ.C:=[⟨[_fqr36,_fqr37],[1,1]⟩,⟨[_fqr141,_fqr142],[1,1]⟩,⟨[_fqr147,_fqr148],[1,1]⟩,⟨[_fqr148,_fqr147],[1,1]⟩,⟨[_fqr96,_fqr250,_fqr228,_fqr251],[3,1,1,2]⟩]
private theorem _fqk2:FQ.allOk 3 _fqc2=true:=by decide +kernel
@[reducible] private noncomputable def _fqc3:List FQ.C:=[⟨[_fqr96,_fqr252,_fqr253,_fqr247,_fqr254],[3,2,1,1,2]⟩]
private theorem _fqk3:FQ.allOk 4 _fqc3=true:=by decide +kernel
@[reducible] private noncomputable def _fqc4:List FQ.C:=[⟨[_fqr2,_fqr222,_fqr223,_fqr224,_fqr225,_fqr226],[2,2,(-1),1,1,4]⟩]
private theorem _fqk4:FQ.allOk 5 _fqc4=true:=by decide +kernel
@[reducible] private noncomputable def _fqc5:List FQ.C:=[⟨[_fqr96,_fqr78,_fqr79,_fqr116,_fqr117,_fqr118,_fqr119],[4,4,4,4,4,4,1]⟩,⟨[_fqr96,_fqr78,_fqr79,_fqr80,_fqr219,_fqr220,_fqr221],[5,3,3,3,4,1,6]⟩,⟨[_fqr96,_fqr78,_fqr255,_fqr256,_fqr257,_fqr258],[2,1,1,1,(-3),1]⟩,⟨[_fqr96,_fqr78,_fqr255,_fqr257,_fqr258,_fqr256],[2,1,1,(-3),1,1]⟩,⟨[_fqr268,_fqr269,_fqr270,_fqr258,_fqr271],[1,1,(-5),1,1]⟩,⟨[_fqr2,_fqr307,_fqr308,_fqr309,_fqr310],[4,4,4,1,4]⟩,⟨[_fqr96,_fqr78,_fqr461,_fqr462,_fqr65,_fqr463,_fqr464],[19,6,8,2,3,3,12]⟩]
private theorem _fqk5:FQ.allOk 6 _fqc5=true:=by decide +kernel
@[reducible] private noncomputable def _fqc6:List FQ.C:=[⟨[_fqr2,_fqr296,_fqr297,_fqr298,_fqr299,_fqr63,_fqr67,_fqr65],[2,62,(-4),2,1,(-62),17,22]⟩,⟨[_fqr2,_fqr465,_fqr466,_fqr65,_fqr467,_fqr468,_fqr446,_fqr469],[8,3,6,4,1,3,9,6]⟩]
private theorem _fqk6:FQ.allOk 7 _fqc6=true:=by decide +kernel
@[reducible] private noncomputable def _fqc7:List FQ.C:=[⟨[_fqr2,_fqr78,_fqr79,_fqr80,_fqr81,_fqr82,_fqr83,_fqr84,_fqr85],[1,51,43,2,2,1,4,1,1]⟩,⟨[_fqr96,_fqr78,_fqr79,_fqr80,_fqr97,_fqr98,_fqr99,_fqr100,_fqr101],[3,43,43,1,12,1,4,1,1]⟩,⟨[_fqr2,_fqr192,_fqr20,_fqr80,_fqr193,_fqr194,_fqr195,_fqr196,_fqr197],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[_fqr2,_fqr192,_fqr20,_fqr80,_fqr193,_fqr194,_fqr195,_fqr196,_fqr198],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[_fqr2,_fqr192,_fqr20,_fqr80,_fqr193,_fqr194,_fqr196,_fqr208,_fqr209],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[_fqr241,_fqr242,_fqr243,_fqr244,_fqr245,_fqr246,_fqr247,_fqr248],[12,36,24,(-9),4,4,28,36]⟩,⟨[_fqr2,_fqr192,_fqr20,_fqr80,_fqr193,_fqr391,_fqr195,_fqr196,_fqr392],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[_fqr2,_fqr192,_fqr20,_fqr80,_fqr193,_fqr391,_fqr195,_fqr196,_fqr393],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[_fqr2,_fqr192,_fqr20,_fqr80,_fqr193,_fqr391,_fqr196,_fqr507,_fqr508],[14,6,6,2,2,12,(-6),1,10]⟩]
private theorem _fqk7:FQ.allOk 8 _fqc7=true:=by decide +kernel
@[reducible] private noncomputable def _fqc8:List FQ.C:=[⟨[_fqr96,_fqr78,_fqr79,_fqr80,_fqr38,_fqr399,_fqr400,_fqr401,_fqr402,_fqr403],[10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[_fqr2,_fqr78,_fqr20,_fqr404,_fqr391,_fqr405,_fqr406,_fqr407,_fqr408,_fqr409],[14,6,2,2,12,6,(-6),1,16,6]⟩,⟨[_fqr96,_fqr78,_fqr79,_fqr424,_fqr425,_fqr426,_fqr454,_fqr455,_fqr456,_fqr457],[20,42,42,25,50,(-10),15,1,5,2]⟩,⟨[_fqr96,_fqr78,_fqr79,_fqr80,_fqr81,_fqr391,_fqr511,_fqr512,_fqr513,_fqr514],[10,14,6,2,2,12,(-6),1,10,6]⟩,⟨[_fqr2,_fqr78,_fqr516,_fqr517,_fqr518,_fqr519,_fqr520,_fqr521,_fqr514,_fqr522],[14,2,2,12,6,(-6),1,6,6,16]⟩]
private theorem _fqk8:FQ.allOk 9 _fqc8=true:=by decide +kernel
@[reducible] private noncomputable def _fqc9:List FQ.C:=[⟨[_fqr2,_fqr78,_fqr20,_fqr424,_fqr425,_fqr426,_fqr427,_fqr428,_fqr429,_fqr430,_fqr416],[105,48,2,60,120,(-10),1,100,4,1,55]⟩]
private theorem _fqk9:FQ.allOk 10 _fqc9=true:=by decide +kernel
@[reducible] private noncomputable def _fqc10:List FQ.C:=[⟨[_fqr2,_fqr78,_fqr434,_fqr435,_fqr436,_fqr437,_fqr438,_fqr439,_fqr440,_fqr441,_fqr442,_fqr443],[292,16,292,92,316,80,584,(-139),8,32,8,236]⟩]
private theorem _fqk10:FQ.allOk 11 _fqc10=true:=by decide +kernel
@[reducible] private noncomputable def _fqc11:List FQ.C:=[⟨[_fqr0,_fqr1,_fqr2,_fqr3,_fqr4,_fqr5,_fqr6,_fqr7,_fqr8,_fqr9,_fqr10,_fqr11,_fqr12,_fqr13,_fqr14,_fqr15],[2,88919534,248156697,777304080,200,57508300,121169952,456882305,1025508775,456914303,1159031186,31998,(-641625316),98469328,57113316,24811034]⟩,⟨[_fqr0,_fqr1,_fqr2,_fqr3,_fqr5,_fqr6,_fqr7,_fqr8,_fqr9,_fqr10,_fqr11,_fqr12,_fqr13,_fqr14,_fqr16,_fqr17],[2,88919534,248156697,777304080,57508300,121169952,456882305,1025508775,456914303,1159031186,31998,(-641625316),98469328,57113316,200,24811034]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr2,_fqr3,_fqr4,_fqr5,_fqr22,_fqr88,_fqr89,_fqr33,_fqr90,_fqr11,_fqr91,_fqr92,_fqr93],[6,266758602,295407984,7298089974,2331912240,600,172524900,363509856,752604686,2967740830,7924362792,509352728,4447365228,985851867,171339948,74433102]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr2,_fqr3,_fqr5,_fqr22,_fqr88,_fqr89,_fqr33,_fqr90,_fqr11,_fqr91,_fqr92,_fqr16,_fqr17],[6,266758602,295407984,7298089974,2331912240,172524900,363509856,752604686,2967740830,7924362792,509352728,4447365228,985851867,171339948,600,74433102]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr2,_fqr3,_fqr4,_fqr5,_fqr22,_fqr88,_fqr89,_fqr33,_fqr90,_fqr11,_fqr92,_fqr94,_fqr95],[6,266758602,295407984,7298089974,2331912240,600,172524900,363509856,752604686,2967740830,7924362792,509352728,4447365228,171339948,911418765,74433102]⟩,⟨[_fqr481,_fqr1,_fqr2,_fqr78,_fqr4,_fqr5,_fqr6,_fqr7,_fqr8,_fqr9,_fqr10,_fqr11,_fqr12,_fqr13,_fqr14,_fqr15],[2,145915820,1025585195,2941476,200,51795720,74466910,207455597,1123860693,207487597,1515623142,32000,(-896957116),118911680,35877382,50398840]⟩,⟨[_fqr481,_fqr1,_fqr2,_fqr78,_fqr5,_fqr6,_fqr7,_fqr8,_fqr9,_fqr10,_fqr11,_fqr12,_fqr13,_fqr14,_fqr276,_fqr482],[2,145915820,1025585195,2941476,51795720,74466910,207455597,1123860693,207487597,1515623142,32000,(-896957116),118911680,35877382,200,50398840]⟩,⟨[_fqr481,_fqr1,_fqr278,_fqr20,_fqr21,_fqr38,_fqr78,_fqr4,_fqr22,_fqr74,_fqr33,_fqr10,_fqr305,_fqr487,_fqr27,_fqr486],[2,145915820,118911680,3219402318,1267114822,295465890,2941476,200,769281585,17265240,295433890,2551537542,396899679,35877382,1109180435,50398840]⟩,⟨[_fqr481,_fqr1,_fqr278,_fqr2,_fqr78,_fqr4,_fqr5,_fqr6,_fqr22,_fqr89,_fqr33,_fqr90,_fqr11,_fqr318,_fqr92,_fqr334],[4,291831640,237823360,7330138060,5882952,400,103591440,33551649,115382171,2431996238,5693942864,599250046,2662760580,759742866,71754764,100797680]⟩,⟨[_fqr481,_fqr1,_fqr278,_fqr2,_fqr78,_fqr5,_fqr6,_fqr22,_fqr89,_fqr33,_fqr90,_fqr11,_fqr318,_fqr92,_fqr276,_fqr482],[4,291831640,237823360,7330138060,5882952,103591440,33551649,115382171,2431996238,5693942864,599250046,2662760580,759742866,71754764,400,100797680]⟩,⟨[_fqr481,_fqr1,_fqr278,_fqr31,_fqr2,_fqr78,_fqr4,_fqr5,_fqr22,_fqr89,_fqr33,_fqr90,_fqr11,_fqr92,_fqr331,_fqr488],[2,145915820,118911680,67103298,3597965732,2941476,200,51795720,74466910,1182446470,2779868134,333176672,1331380290,35877382,329472593,50398840]⟩]
private theorem _fqk11:FQ.allOk 15 _fqc11=true:=by decide +kernel
@[reducible] private noncomputable def _fqc12:List FQ.C:=[⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr3,_fqr4,_fqr5,_fqr22,_fqr10,_fqr23,_fqr24,_fqr25,_fqr26,_fqr27,_fqr28],[4,177839068,196938656,13342159680,89019617636,61198173328,1554608160,400,115016600,1482455076,17142613132,1482455076,(-3285738809),114226632,49622068,1240115172,1482455076]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr31,_fqr2,_fqr3,_fqr4,_fqr32,_fqr6,_fqr7,_fqr33,_fqr9,_fqr24,_fqr25,_fqr26,_fqr34,_fqr35],[6,266758602,295407984,663264586,136387488,2331912240,600,6064967058,363509856,996867228,4251440478,2722116228,(-2788223875),171339948,74433102,57508300,6927591558]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr20,_fqr38,_fqr3,_fqr4,_fqr22,_fqr33,_fqr10,_fqr24,_fqr25,_fqr26,_fqr27,_fqr39,_fqr40,_fqr41],[4,177839068,196938656,2254322942,3158228905,1554608160,400,1482455076,122463158,4872903870,(-895911657),114226632,49622068,1240115172,447828251,57508300,1470739502]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr38,_fqr3,_fqr4,_fqr32,_fqr22,_fqr33,_fqr10,_fqr24,_fqr25,_fqr26,_fqr27,_fqr42],[4,177839068,196938656,4954269504,5516375448,664578152,1554608160,400,575083000,1482455076,1593202660,5768560372,(-895911657),114226632,49622068,1240115172,57508300]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr20,_fqr21,_fqr38,_fqr3,_fqr4,_fqr32,_fqr43,_fqr22,_fqr10,_fqr24,_fqr25,_fqr26,_fqr27,_fqr44],[4,177839068,196938656,2065877448,1593202660,1725312996,1554608160,400,575083000,89431156,1482455076,3468228372,(-895911657),114226632,49622068,1240115172,57508300]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr38,_fqr3,_fqr4,_fqr22,_fqr10,_fqr24,_fqr25,_fqr26,_fqr27,_fqr39,_fqr45],[4,177839068,196938656,1635817844,3216043448,1593202660,952119652,1554608160,400,1482455076,4043311372,(-895911657),114226632,49622068,1240115172,862624500,57508300]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr38,_fqr3,_fqr4,_fqr32,_fqr22,_fqr10,_fqr24,_fqr25,_fqr26,_fqr27,_fqr46],[12,533517204,590815968,306789532,6197632344,4779607980,5444232456,4663824480,1200,1150166000,4447365228,10404685116,(-2687734971),342679896,148866204,3720345516,28754150]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr38,_fqr3,_fqr4,_fqr32,_fqr22,_fqr10,_fqr24,_fqr25,_fqr26,_fqr27,_fqr47],[12,533517204,590815968,1456955532,8497964344,4779607980,5444232456,4663824480,1200,575083000,4447365228,11554851116,(-2687734971),342679896,148866204,3720345516,14377075]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr38,_fqr3,_fqr4,_fqr22,_fqr10,_fqr48,_fqr24,_fqr25,_fqr26,_fqr27,_fqr49,_fqr50,_fqr41,_fqr51],[8,355678136,393877312,7701966944,3109216320,800,2964910152,7104888126,359753978,(-1791823314),228453264,99244136,2480230344,50905983,868165,2168285660,64110617]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr38,_fqr3,_fqr4,_fqr22,_fqr9,_fqr10,_fqr24,_fqr25,_fqr26,_fqr27,_fqr49,_fqr50,_fqr41,_fqr52],[8,355678136,393877312,7420614752,3109216320,800,1401345620,1563564532,4900217424,(-1791823314),228453264,99244136,916665812,50905983,1924186675,2168285660,64110617]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr38,_fqr3,_fqr4,_fqr22,_fqr9,_fqr10,_fqr24,_fqr25,_fqr26,_fqr27,_fqr49,_fqr50,_fqr41,_fqr53],[16,711356272,787754624,13559017164,6218432640,1600,2802691240,3127129064,9800434848,(-3583646628),456906528,198488272,1833331624,165922583,4168926435,3054358980,64110617]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr38,_fqr3,_fqr4,_fqr22,_fqr9,_fqr10,_fqr24,_fqr25,_fqr26,_fqr27,_fqr49,_fqr50,_fqr41,_fqr54],[52,2311907884,2560202528,46310677378,20209906080,5200,7826534190,11445381798,30569200916,(-11646851541),1484946216,645086884,4676115438,362944198,12026383760,13452750620,64110617]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr38,_fqr3,_fqr4,_fqr22,_fqr9,_fqr10,_fqr24,_fqr25,_fqr26,_fqr27,_fqr49,_fqr50,_fqr41,_fqr55],[112,4979493904,5514282368,101324181848,43529028480,11200,19618838680,21889903448,68603043936,(-25085526396),3198345696,1389417904,12833321368,840904996,27579719620,27791574560,64110617]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr38,_fqr3,_fqr4,_fqr32,_fqr22,_fqr10,_fqr24,_fqr25,_fqr26,_fqr27,_fqr42],[4,177839068,196938656,3361066844,5516375448,1593202660,664578152,1554608160,400,575083000,1482455076,5768560372,(-895911657),114226632,49622068,1240115172,57508300]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr21,_fqr38,_fqr3,_fqr4,_fqr32,_fqr22,_fqr10,_fqr24,_fqr25,_fqr26,_fqr27,_fqr50,_fqr56,_fqr44],[100,4445976700,4923466400,29500679260,55697991040,38865204000,10000,24706462240,37061376900,66046934820,(-22397791425),2855665800,1240551700,31002879300,22894553380,516469362,921238138]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr20,_fqr21,_fqr38,_fqr3,_fqr4,_fqr22,_fqr10,_fqr24,_fqr25,_fqr26,_fqr27,_fqr49,_fqr50,_fqr45],[4,177839068,196938656,1490794448,1018119660,2389827152,1554608160,400,1482455076,3468228372,(-895911657),114226632,49622068,1240115172,28754150,233201906,28754150]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr31,_fqr2,_fqr20,_fqr3,_fqr4,_fqr6,_fqr7,_fqr9,_fqr10,_fqr24,_fqr25,_fqr26,_fqr49,_fqr57],[4,177839068,196938656,862560504,1282212340,1801831092,1554608160,400,242339904,2964910152,2964910152,1167896372,(-895911657),114226632,49622068,57508300,1725249000]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr20,_fqr21,_fqr38,_fqr3,_fqr4,_fqr22,_fqr33,_fqr10,_fqr24,_fqr25,_fqr26,_fqr27,_fqr39,_fqr58],[4,177839068,196938656,3216043448,641147004,952119652,1554608160,400,1482455076,952055656,4043311372,(-895911657),114226632,49622068,1240115172,862624500,57508300]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr38,_fqr3,_fqr4,_fqr22,_fqr10,_fqr24,_fqr25,_fqr26,_fqr27,_fqr59,_fqr51,_fqr41],[16,711356272,787754624,5044780181,4493374892,15403933888,6218432640,1600,5929820304,16965523528,(-3583646628),456906528,198488272,4960460688,50905983,179127217,5863750810]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr38,_fqr3,_fqr4,_fqr22,_fqr10,_fqr24,_fqr25,_fqr26,_fqr27,_fqr59,_fqr45],[44,1956229748,2166325216,8505126784,30200730928,15799980260,19962185672,17100689760,4400,16307005836,42751176092,(-9855028227),1256492952,545842748,13641266892,172524900,460066400]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr38,_fqr3,_fqr4,_fqr43,_fqr22,_fqr10,_fqr24,_fqr25,_fqr26,_fqr27,_fqr60,_fqr61,_fqr52,_fqr41],[8,355678136,393877312,6769077652,3109216320,800,2215101632,2964910152,4900217424,(-1791823314),228453264,99244136,2480230344,3127129064,50905983,64110617,2168285660]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr38,_fqr3,_fqr4,_fqr32,_fqr22,_fqr33,_fqr10,_fqr24,_fqr25,_fqr26,_fqr27,_fqr60,_fqr56,_fqr44],[20,889195340,984693280,11580006600,7773040800,2000,5381700840,7412275380,5459727460,12328570180,(-4479558285),571133160,248110340,6200575860,2202041960,125314292,162227208]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr38,_fqr3,_fqr4,_fqr22,_fqr33,_fqr10,_fqr48,_fqr24,_fqr25,_fqr26,_fqr27,_fqr59,_fqr60,_fqr45],[44,1956229748,2166325216,19962185672,17100689760,4400,16307005836,15799980260,18446069048,24305107044,(-9855028227),1256492952,545842748,13641266892,172524900,18409483160,460066400]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr38,_fqr3,_fqr4,_fqr32,_fqr22,_fqr33,_fqr10,_fqr48,_fqr24,_fqr25,_fqr26,_fqr27,_fqr60,_fqr46],[12,533517204,590815968,5444232456,4663824480,1200,1150166000,4447365228,4779607980,5318287604,5086397512,(-2687734971),342679896,148866204,3720345516,3975162680,28754150]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr38,_fqr3,_fqr4,_fqr32,_fqr22,_fqr33,_fqr10,_fqr48,_fqr24,_fqr25,_fqr26,_fqr27,_fqr60,_fqr47],[12,533517204,590815968,5444232456,4663824480,1200,575083000,4447365228,4779607980,5318287604,6236563512,(-2687734971),342679896,148866204,3720345516,3975162680,14377075]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr38,_fqr3,_fqr4,_fqr22,_fqr33,_fqr10,_fqr48,_fqr24,_fqr25,_fqr26,_fqr27,_fqr59,_fqr60,_fqr53],[44,1956229748,2166325216,19962185672,17100689760,4400,16307005836,15799980260,18446069048,24305107044,(-9855028227),1256492952,545842748,13641266892,172524900,18409483160,460066400]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr38,_fqr3,_fqr4,_fqr43,_fqr22,_fqr10,_fqr24,_fqr25,_fqr26,_fqr27,_fqr59,_fqr60,_fqr54,_fqr41],[100,4445976700,4923466400,81007477490,38865204000,10000,36762375350,37061376900,57670173460,(-22397791425),2855665800,1240551700,31002879300,362944198,46254201980,179127217,36200624520]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr38,_fqr3,_fqr4,_fqr32,_fqr22,_fqr33,_fqr10,_fqr48,_fqr24,_fqr25,_fqr26,_fqr27,_fqr60,_fqr44],[4,177839068,196938656,1814744152,1554608160,400,575083000,1482455076,1593202660,1964456868,1503771504,(-895911657),114226632,49622068,1240115172,941665560,57508300]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr38,_fqr3,_fqr4,_fqr43,_fqr22,_fqr10,_fqr24,_fqr25,_fqr26,_fqr27,_fqr59,_fqr60,_fqr55,_fqr41],[208,9247631536,10240810112,171791493972,80839624320,20800,71450178652,77087663952,127405653024,(-46587406164),5939784864,2580347536,64485988944,840904996,81305355664,179127217,74437488360]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr2,_fqr3,_fqr4,_fqr6,_fqr25,_fqr24,_fqr26,_fqr59,_fqr62,_fqr63,_fqr64,_fqr65,_fqr66,_fqr67],[4,177839068,196938656,2450108712,1554608160,400,242339904,114226632,(-895911657),49622068,57508300,1132435628,6463781956,4600664000,2964910152,4995367028,9883636524]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr2,_fqr38,_fqr3,_fqr4,_fqr32,_fqr6,_fqr7,_fqr9,_fqr24,_fqr25,_fqr26,_fqr68,_fqr51],[4,177839068,196938656,1399480450,4175357712,2626164546,1554608160,400,575083000,242339904,4649037804,3806973978,(-895911657),114226632,49622068,5768560372,57508300]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr2,_fqr20,_fqr38,_fqr3,_fqr4,_fqr32,_fqr6,_fqr7,_fqr9,_fqr24,_fqr25,_fqr26,_fqr68,_fqr52],[4,177839068,196938656,1875025712,651537100,1725312996,1554608160,400,575083000,242339904,4150408904,3557659528,(-895911657),114226632,49622068,3468228372,57508300]⟩]
private theorem _fqk12:FQ.allOk 16 _fqc12=true:=by decide +kernel
@[reducible] private noncomputable def _fqc13:List FQ.C:=[⟨[_fqr0,_fqr1,_fqr18,_fqr2,_fqr38,_fqr3,_fqr4,_fqr6,_fqr7,_fqr69,_fqr8,_fqr9,_fqr24,_fqr25,_fqr26,_fqr68,_fqr53],[4,177839068,196938656,2411881662,1725312996,1554608160,400,242339904,6987596854,1725249000,38227050,2369266478,(-895911657),114226632,49622068,5768560372,57508300]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr2,_fqr20,_fqr38,_fqr3,_fqr4,_fqr32,_fqr6,_fqr7,_fqr9,_fqr24,_fqr25,_fqr26,_fqr68,_fqr54],[12,533517204,590815968,5625077136,804445300,5751021988,4663824480,1200,1150166000,727019712,11301060712,10097895584,(-2687734971),342679896,148866204,10404685116,28754150]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr38,_fqr3,_fqr4,_fqr32,_fqr6,_fqr7,_fqr8,_fqr9,_fqr24,_fqr25,_fqr26,_fqr68,_fqr55],[12,533517204,590815968,6373020486,528167502,4663824480,1200,575083000,727019712,17271858548,6775243136,9695672934,(-2687734971),342679896,148866204,11554851116,14377075]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr38,_fqr3,_fqr4,_fqr22,_fqr10,_fqr24,_fqr25,_fqr26,_fqr27,_fqr70,_fqr51,_fqr41],[4,177839068,196938656,900610999,868813808,4190356692,1554608160,400,1482455076,4071694272,(-895911657),114226632,49622068,1240115172,16968661,40539639,1593202660]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr38,_fqr3,_fqr4,_fqr32,_fqr22,_fqr33,_fqr10,_fqr24,_fqr25,_fqr26,_fqr27,_fqr44],[4,177839068,196938656,1503771504,2065877448,1814744152,1554608160,400,575083000,1482455076,1593202660,3468228372,(-895911657),114226632,49622068,1240115172,57508300]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr38,_fqr3,_fqr4,_fqr22,_fqr33,_fqr10,_fqr24,_fqr25,_fqr26,_fqr27,_fqr70,_fqr45],[4,177839068,196938656,2452658454,3216043448,1814744152,1554608160,400,1482455076,1593202660,4043311372,(-895911657),114226632,49622068,1240115172,17252490,40255810]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr38,_fqr3,_fqr4,_fqr32,_fqr22,_fqr33,_fqr10,_fqr24,_fqr25,_fqr26,_fqr27,_fqr46],[12,533517204,590815968,5086397512,6197632344,5444232456,4663824480,1200,1150166000,4447365228,4779607980,10404685116,(-2687734971),342679896,148866204,3720345516,28754150]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr38,_fqr3,_fqr4,_fqr32,_fqr22,_fqr33,_fqr10,_fqr24,_fqr25,_fqr26,_fqr27,_fqr47],[12,533517204,590815968,6236563512,8497964344,5444232456,4663824480,1200,575083000,4447365228,4779607980,11554851116,(-2687734971),342679896,148866204,3720345516,14377075]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr38,_fqr3,_fqr4,_fqr43,_fqr22,_fqr9,_fqr10,_fqr24,_fqr25,_fqr26,_fqr27,_fqr70,_fqr52,_fqr41],[4,177839068,196938656,3469382131,1554608160,400,749985075,700672810,781782266,2450108712,(-895911657),114226632,49622068,458332906,16968661,40539639,1593202660]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr20,_fqr21,_fqr38,_fqr3,_fqr4,_fqr32,_fqr22,_fqr33,_fqr10,_fqr24,_fqr25,_fqr26,_fqr27,_fqr44],[4,177839068,196938656,2065877448,1503771504,1814744152,1554608160,400,575083000,1482455076,89431156,3468228372,(-895911657),114226632,49622068,1240115172,57508300]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr20,_fqr21,_fqr38,_fqr3,_fqr4,_fqr22,_fqr10,_fqr48,_fqr24,_fqr25,_fqr26,_fqr27,_fqr70,_fqr45],[4,177839068,196938656,1497131860,1593202660,1814744152,1554608160,400,1482455076,3183855578,859455794,(-895911657),114226632,49622068,1240115172,17252490,40255810]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr20,_fqr21,_fqr38,_fqr3,_fqr4,_fqr32,_fqr22,_fqr10,_fqr48,_fqr24,_fqr25,_fqr26,_fqr27,_fqr46],[12,533517204,590815968,5584053280,4779607980,5444232456,4663824480,1200,1150166000,4447365228,10097895584,306789532,(-2687734971),342679896,148866204,3720345516,28754150]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr20,_fqr21,_fqr38,_fqr3,_fqr4,_fqr22,_fqr10,_fqr48,_fqr24,_fqr25,_fqr26,_fqr27,_fqr70,_fqr53],[4,177839068,196938656,1497131860,1593202660,1814744152,1554608160,400,1482455076,3183855578,859455794,(-895911657),114226632,49622068,1240115172,17252490,40255810]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr38,_fqr3,_fqr4,_fqr43,_fqr22,_fqr9,_fqr10,_fqr24,_fqr25,_fqr26,_fqr27,_fqr70,_fqr54,_fqr41],[76,3378942292,3741834464,64904769514,29537555040,7600,12830829060,10880405050,17286241394,44119687188,(-17022321483),2170306008,942819292,6275946874,362944198,121618917,30270850540]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr38,_fqr3,_fqr4,_fqr43,_fqr22,_fqr9,_fqr10,_fqr24,_fqr25,_fqr26,_fqr27,_fqr70,_fqr55,_fqr41],[160,7113562720,7877546240,139586078020,62184326400,16000,29188610220,28026912400,31271290640,98004348480,(-35836466280),4569065280,1984882720,18333316240,840904996,121618917,63728106400]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr38,_fqr71,_fqr3,_fqr4,_fqr72,_fqr9,_fqr10,_fqr24,_fqr25,_fqr26,_fqr73],[4,177839068,196938656,2860318592,9628143880,520184604,355953940,357356504,1554608160,400,54431624,1179530196,6606340420,(-1035541665),114226632,49622068,60584976]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr3,_fqr5,_fqr22,_fqr10,_fqr23,_fqr24,_fqr25,_fqr16,_fqr17,_fqr27,_fqr28],[4,177839068,196938656,13342159680,89019617636,61198173328,1554608160,115016600,1482455076,17142613132,1482455076,(-3285738809),114226632,400,49622068,1240115172,1482455076]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr31,_fqr2,_fqr3,_fqr32,_fqr6,_fqr7,_fqr33,_fqr9,_fqr24,_fqr25,_fqr16,_fqr17,_fqr34,_fqr35],[6,266758602,295407984,663264586,136387488,2331912240,6064967058,363509856,996867228,4251440478,2722116228,(-2788223875),171339948,600,74433102,57508300,6927591558]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr38,_fqr3,_fqr32,_fqr22,_fqr10,_fqr24,_fqr25,_fqr16,_fqr17,_fqr27,_fqr40],[4,177839068,196938656,773193344,5516375448,1593202660,664578152,1554608160,575083000,1482455076,5768560372,(-895911657),114226632,400,49622068,1240115172,57508300]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr31,_fqr20,_fqr3,_fqr32,_fqr6,_fqr7,_fqr33,_fqr9,_fqr10,_fqr24,_fqr25,_fqr16,_fqr17,_fqr49],[4,177839068,196938656,419523844,2244867752,1554608160,1725249000,242339904,2964910152,443036660,2964910152,1167896372,(-895911657),114226632,400,49622068,57508300]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr20,_fqr21,_fqr38,_fqr3,_fqr22,_fqr33,_fqr10,_fqr24,_fqr25,_fqr16,_fqr17,_fqr27,_fqr39,_fqr58],[4,177839068,196938656,3216043448,641147004,952119652,1554608160,1482455076,952055656,4043311372,(-895911657),114226632,400,49622068,1240115172,862624500,57508300]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr2,_fqr3,_fqr32,_fqr6,_fqr7,_fqr8,_fqr33,_fqr9,_fqr24,_fqr25,_fqr16,_fqr17,_fqr34,_fqr59],[600,26675860200,29540798400,248856731875,233191224000,537220790220,36350985600,72296486465,27390236335,479924520470,244821386465,(-128724570410),17133994800,60000,7443310200,1132435628,6927591558]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr2,_fqr3,_fqr32,_fqr6,_fqr7,_fqr8,_fqr33,_fqr9,_fqr10,_fqr24,_fqr25,_fqr16,_fqr17,_fqr70],[4,177839068,196938656,1387660046,1554608160,4025581000,242339904,482548354,182029798,3162892504,1632714354,17730372,(-895911657),114226632,400,49622068,57508300]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr38,_fqr71,_fqr3,_fqr72,_fqr9,_fqr10,_fqr24,_fqr25,_fqr16,_fqr17,_fqr73],[4,177839068,196938656,2860318592,9628143880,520184604,355953940,357356504,1554608160,54431624,1179530196,6606340420,(-1035541665),114226632,400,49622068,60584976]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr20,_fqr21,_fqr3,_fqr4,_fqr32,_fqr22,_fqr74,_fqr33,_fqr9,_fqr75,_fqr76,_fqr27,_fqr77,_fqr35],[6,266758602,295407984,841253612,1615696526,2331912240,600,6927591558,1571865186,57508300,6927495564,996867228,(-2788223875),171339948,2588554530,74433102,6927591558]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr38,_fqr3,_fqr4,_fqr32,_fqr22,_fqr10,_fqr75,_fqr76,_fqr27,_fqr77,_fqr40],[4,177839068,196938656,773193344,5516375448,1593202660,664578152,1554608160,400,575083000,1482455076,5768560372,(-895911657),114226632,1240115172,49622068,57508300]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr31,_fqr20,_fqr3,_fqr4,_fqr32,_fqr6,_fqr7,_fqr33,_fqr9,_fqr10,_fqr75,_fqr76,_fqr77,_fqr49],[4,177839068,196938656,419523844,2244867752,1554608160,400,1725249000,242339904,2964910152,443036660,2964910152,1167896372,(-895911657),114226632,49622068,57508300]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr20,_fqr21,_fqr38,_fqr3,_fqr4,_fqr22,_fqr33,_fqr10,_fqr75,_fqr76,_fqr27,_fqr77,_fqr39,_fqr58],[4,177839068,196938656,3216043448,641147004,952119652,1554608160,400,1482455076,952055656,4043311372,(-895911657),114226632,1240115172,49622068,862624500,57508300]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr31,_fqr2,_fqr3,_fqr4,_fqr32,_fqr6,_fqr7,_fqr74,_fqr33,_fqr9,_fqr75,_fqr76,_fqr77,_fqr59],[300,13337930100,14770399200,13234790985,101107544932,116595612000,30000,277103662320,4586265264,9075678792,566217814,246545092740,119119276980,(-64362285205),8566997400,3721655100,3463795779]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr31,_fqr2,_fqr3,_fqr4,_fqr32,_fqr6,_fqr7,_fqr33,_fqr9,_fqr10,_fqr75,_fqr76,_fqr77,_fqr70],[4,177839068,196938656,364059596,1205630248,1554608160,400,4025581000,242339904,664578152,2798832908,1814744152,17730372,(-895911657),114226632,49622068,57508300]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr38,_fqr71,_fqr3,_fqr4,_fqr72,_fqr9,_fqr10,_fqr75,_fqr76,_fqr73,_fqr77],[4,177839068,196938656,2860318592,9628143880,520184604,355953940,357356504,1554608160,400,54431624,1179530196,6606340420,(-1035541665),114226632,60584976,49622068]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr20,_fqr38,_fqr3,_fqr4,_fqr72,_fqr33,_fqr9,_fqr10,_fqr23,_fqr48,_fqr86,_fqr87,_fqr73,_fqr77],[4,177839068,196938656,2867137488,1070666948,1554608160,400,54431624,520184604,1179530196,3225837224,357356504,2665790188,1035541665,114226632,60584976,49622068]⟩]
private theorem _fqk13:FQ.allOk 16 _fqc13=true:=by decide +kernel
@[reducible] private noncomputable def _fqc14:List FQ.C:=[⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr38,_fqr3,_fqr4,_fqr6,_fqr69,_fqr33,_fqr9,_fqr10,_fqr86,_fqr87,_fqr34,_fqr77],[12,533517204,590815968,10396387240,23718607800,134242728,4663824480,1200,727019712,1725249000,9955354980,1859491728,13855183116,2112651971,342679896,115016600,148866204]⟩,⟨[_fqr102,_fqr103,_fqr31,_fqr20,_fqr21,_fqr112,_fqr3,_fqr13,_fqr22,_fqr106,_fqr113,_fqr107,_fqr108,_fqr109,_fqr110,_fqr27,_fqr114],[3,147703992,322816623,149633449,4997469916,3463795779,1165956120,300,1284366207,133379301,28754150,85669974,725873871,37216551,227440257,1792710879,43559479]⟩,⟨[_fqr102,_fqr103,_fqr31,_fqr21,_fqr3,_fqr13,_fqr22,_fqr106,_fqr16,_fqr113,_fqr107,_fqr108,_fqr109,_fqr110,_fqr27,_fqr115,_fqr111],[12,590815968,692732696,19391345868,4663824480,1200,5137464828,533517204,26513298640,115016600,342679896,16160144804,148866204,311227232,7170843516,13855183116,3289557863]⟩,⟨[_fqr102,_fqr103,_fqr31,_fqr21,_fqr112,_fqr3,_fqr13,_fqr22,_fqr106,_fqr16,_fqr107,_fqr108,_fqr109,_fqr110,_fqr120,_fqr27,_fqr111],[1,49234664,1543358808,1615945489,579515593,388652040,100,370613769,44459767,4021672534,28556658,2252794224,12405517,1511566686,28754150,310028793,33403757]⟩,⟨[_fqr102,_fqr103,_fqr31,_fqr21,_fqr3,_fqr132,_fqr13,_fqr5,_fqr6,_fqr22,_fqr88,_fqr106,_fqr16,_fqr107,_fqr108,_fqr133,_fqr134],[12,590815968,381505464,1252545636,2345762108,2318062372,1200,345049800,712929856,14089856,8866550744,533517204,16618594688,342679896,11212792828,831494473,148866204]⟩,⟨[_fqr102,_fqr103,_fqr31,_fqr21,_fqr3,_fqr132,_fqr13,_fqr5,_fqr6,_fqr22,_fqr88,_fqr106,_fqr16,_fqr24,_fqr137,_fqr134,_fqr108],[12,590815968,381505464,1252545636,2345762108,2318062372,1200,345049800,712929856,14089856,8866550744,533517204,16618594688,196545215,342679896,148866204,11212792828]⟩,⟨[_fqr102,_fqr103,_fqr31,_fqr21,_fqr3,_fqr132,_fqr13,_fqr5,_fqr6,_fqr22,_fqr88,_fqr24,_fqr137,_fqr140,_fqr108,_fqr127,_fqr134],[12,590815968,381505464,1252545636,2345762108,2318062372,1200,345049800,712929856,14089856,8866550744,196545215,342679896,16618594688,11212792828,(-533517204),148866204]⟩,⟨[_fqr102,_fqr103,_fqr31,_fqr21,_fqr3,_fqr132,_fqr13,_fqr5,_fqr6,_fqr22,_fqr88,_fqr24,_fqr137,_fqr108,_fqr128,_fqr129,_fqr134],[12,590815968,381505464,1252545636,2345762108,2318062372,1200,345049800,712929856,14089856,8866550744,196545215,342679896,11212792828,(-16440755620),177839068,148866204]⟩,⟨[_fqr102,_fqr103,_fqr31,_fqr21,_fqr3,_fqr132,_fqr13,_fqr5,_fqr6,_fqr22,_fqr88,_fqr24,_fqr137,_fqr108,_fqr130,_fqr131,_fqr134],[12,590815968,381505464,1252545636,2345762108,2318062372,1200,345049800,712929856,14089856,8866550744,196545215,342679896,11212792828,16085077484,533517204,148866204]⟩,⟨[_fqr102,_fqr2,_fqr3,_fqr132,_fqr13,_fqr5,_fqr22,_fqr88,_fqr106,_fqr16,_fqr122,_fqr143,_fqr144,_fqr145,_fqr146,_fqr14,_fqr134],[12,12638652540,2345762108,2318062372,1200,345049800,727019712,7440691032,533517204,2345891048,2678405348,8152882016,3059910812,831494473,342679896,590815968,148866204]⟩,⟨[_fqr102,_fqr1,_fqr2,_fqr3,_fqr13,_fqr5,_fqr6,_fqr22,_fqr89,_fqr174,_fqr8,_fqr153,_fqr175,_fqr125,_fqr178,_fqr169,_fqr177],[6,266758602,2669442033,2331912240,600,172524900,158587224,204922632,1924971942,960897645,190752732,517373872,3813088723,3170254086,295407984,171339948,74433102]⟩,⟨[_fqr275,_fqr1,_fqr2,_fqr3,_fqr4,_fqr5,_fqr6,_fqr7,_fqr8,_fqr9,_fqr10,_fqr90,_fqr12,_fqr13,_fqr14,_fqr15,_fqr71],[2,397490180,1012383927,7581144,231470052,51758470,73250794,191927813,1123088795,191927813,1529906082,32000,(-1221586514),106485676,90641296,13139344,38578308]⟩,⟨[_fqr275,_fqr1,_fqr2,_fqr3,_fqr5,_fqr6,_fqr7,_fqr8,_fqr9,_fqr10,_fqr90,_fqr12,_fqr13,_fqr14,_fqr15,_fqr276,_fqr277],[2,397490180,1012383927,7581144,51758470,73250794,191927813,1123088795,191927813,1529906082,32000,(-1221586514),106485676,90641296,13139344,231470052,38578308]⟩,⟨[_fqr275,_fqr1,_fqr278,_fqr279,_fqr19,_fqr20,_fqr38,_fqr3,_fqr4,_fqr22,_fqr74,_fqr33,_fqr10,_fqr305,_fqr306,_fqr27,_fqr277],[12,2384941080,638914056,543847776,7764414520,19562204812,1679083248,45486864,1388820312,4566151464,103516940,9443305768,15390644892,2867597171,78836064,6611053260,231469848]⟩,⟨[_fqr275,_fqr1,_fqr278,_fqr2,_fqr3,_fqr4,_fqr5,_fqr11,_fqr313,_fqr314,_fqr315,_fqr282,_fqr316,_fqr60,_fqr65,_fqr317,_fqr246],[4,794980360,212971352,7330757608,15162288,462940104,103516940,64000,26278688,(-689629321),181282592,77156616,5689845380,6887463580,2337030040,146501588,3059876164]⟩,⟨[_fqr275,_fqr1,_fqr278,_fqr31,_fqr20,_fqr78,_fqr132,_fqr4,_fqr5,_fqr33,_fqr318,_fqr313,_fqr315,_fqr282,_fqr65,_fqr317,_fqr319],[2,397490180,106485676,2250482603,2840617677,1414896201,1422477345,231470052,51758470,594440087,366416012,13139344,90641296,38578308,1168515020,73250794,2737493953]⟩,⟨[_fqr275,_fqr1,_fqr278,_fqr2,_fqr112,_fqr3,_fqr4,_fqr5,_fqr6,_fqr318,_fqr313,_fqr315,_fqr282,_fqr316,_fqr60,_fqr65,_fqr320],[1,198745090,53242838,1067736361,764969041,3790572,115735026,25879235,36625397,18830930,6569672,45320648,19289154,1422461345,1721865895,657508304,764953041]⟩,⟨[_fqr275,_fqr1,_fqr278,_fqr2,_fqr3,_fqr4,_fqr5,_fqr6,_fqr11,_fqr313,_fqr314,_fqr315,_fqr282,_fqr316,_fqr60,_fqr65,_fqr246],[4,794980360,212971352,7330757608,15162288,462940104,103516940,146501588,64000,26278688,(-689629321),181282592,77156616,5689845380,6887463580,2630033216,3059876164]⟩,⟨[_fqr275,_fqr1,_fqr278,_fqr31,_fqr20,_fqr78,_fqr132,_fqr4,_fqr5,_fqr6,_fqr33,_fqr318,_fqr313,_fqr315,_fqr282,_fqr65,_fqr319],[2,397490180,106485676,2250482603,2840617677,1414896201,1422477345,231470052,51758470,73250794,594440087,366416012,13139344,90641296,38578308,1315016608,2737493953]⟩,⟨[_fqr275,_fqr1,_fqr278,_fqr31,_fqr2,_fqr3,_fqr4,_fqr5,_fqr89,_fqr318,_fqr313,_fqr315,_fqr282,_fqr316,_fqr60,_fqr325,_fqr330],[1,198745090,53242838,764953041,1067736361,3790572,115735026,25879235,764969041,18830930,6569672,45320648,19289154,657508304,1721865895,180711531,36625397]⟩,⟨[_fqr275,_fqr1,_fqr278,_fqr2,_fqr3,_fqr4,_fqr5,_fqr6,_fqr90,_fqr318,_fqr313,_fqr315,_fqr282,_fqr316,_fqr63,_fqr65,_fqr66],[1,198745090,53242838,1067736361,3790572,115735026,25879235,36625397,764969041,18830930,6569672,45320648,19289154,657508304,191927813,657508304,764953041]⟩,⟨[_fqr275,_fqr1,_fqr278,_fqr279,_fqr2,_fqr3,_fqr5,_fqr22,_fqr88,_fqr89,_fqr33,_fqr90,_fqr318,_fqr313,_fqr276,_fqr277,_fqr316],[3,596235270,159728514,135961944,5498068206,11371716,77637705,109876191,595489792,1157282738,2294859123,1137624385,56492790,19709016,347205078,57867462,1972524912]⟩,⟨[_fqr275,_fqr1,_fqr278,_fqr279,_fqr31,_fqr2,_fqr3,_fqr4,_fqr5,_fqr22,_fqr89,_fqr33,_fqr90,_fqr11,_fqr313,_fqr331,_fqr332],[1,198745090,53242838,45320648,62018512,1770670890,3790572,115735026,25879235,36625397,584257510,1360442833,180711531,657508304,6569672,183208006,19289154]⟩,⟨[_fqr481,_fqr1,_fqr278,_fqr19,_fqr20,_fqr38,_fqr71,_fqr78,_fqr4,_fqr5,_fqr9,_fqr10,_fqr280,_fqr483,_fqr484,_fqr28,_fqr73],[172,12548760520,10226404480,88893719538,347376783990,17825156731,11857347141,252966936,17200,2853393355,49244159645,272631755904,(-42999960276),3085454852,4334300240,3852154316,1601038565]⟩,⟨[_fqr481,_fqr1,_fqr278,_fqr20,_fqr21,_fqr78,_fqr4,_fqr32,_fqr5,_fqr22,_fqr33,_fqr280,_fqr483,_fqr484,_fqr28,_fqr27,_fqr35],[4,291831640,237823360,44726573448,47256453830,5882952,400,17676429474,103591440,1331380290,4362562574,(-7863207579),71754764,100797680,1331380290,1182446470,19007809764]⟩,⟨[_fqr481,_fqr1,_fqr278,_fqr19,_fqr20,_fqr38,_fqr78,_fqr4,_fqr32,_fqr22,_fqr10,_fqr280,_fqr483,_fqr484,_fqr28,_fqr27,_fqr40],[42,3064232220,2497145280,9243672602,49089010542,5919951722,61770996,4200,5296134616,13979493045,66168381390,(-10432575427),753425022,1058375640,142415984,12415687935,543855060]⟩,⟨[_fqr481,_fqr1,_fqr278,_fqr20,_fqr78,_fqr4,_fqr32,_fqr6,_fqr7,_fqr33,_fqr9,_fqr10,_fqr280,_fqr483,_fqr484,_fqr28,_fqr49],[106,7733538460,6302319040,95537290570,155898228,10600,39986372332,3946746230,65798255098,7483626952,68180705234,67170995742,(-27993421723),1901501246,2671138520,1191225068,1372586580]⟩,⟨[_fqr481,_fqr1,_fqr278,_fqr20,_fqr38,_fqr78,_fqr4,_fqr43,_fqr22,_fqr10,_fqr280,_fqr483,_fqr484,_fqr28,_fqr27,_fqr39,_fqr58],[42,3064232220,2497145280,27049976174,1353623848,61770996,4200,7214395182,13979493045,49710313606,(-10432575427),753425022,1058375640,142415984,12415687935,8229033892,543855060]⟩,⟨[_fqr481,_fqr1,_fqr278,_fqr19,_fqr20,_fqr38,_fqr78,_fqr4,_fqr32,_fqr22,_fqr10,_fqr280,_fqr483,_fqr484,_fqr28,_fqr27,_fqr51],[42,3064232220,2497145280,33717150302,49089010542,5919951722,61770996,4200,5296134616,13979493045,66168381390,(-10432575427),753425022,1058375640,142415984,12415687935,543855060]⟩,⟨[_fqr481,_fqr1,_fqr278,_fqr19,_fqr20,_fqr38,_fqr78,_fqr4,_fqr32,_fqr22,_fqr10,_fqr280,_fqr483,_fqr484,_fqr28,_fqr27,_fqr52],[42,3064232220,2497145280,1085846702,16457706942,16797052922,61770996,4200,5296134616,13979493045,44414178990,(-10432575427),753425022,1058375640,142415984,12415687935,543855060]⟩,⟨[_fqr481,_fqr1,_fqr278,_fqr19,_fqr20,_fqr38,_fqr78,_fqr4,_fqr22,_fqr10,_fqr280,_fqr483,_fqr484,_fqr28,_fqr27,_fqr59,_fqr53],[4610,336335965100,274091422400,1036219094310,2726104479430,1835839347970,6780102180,461000,1534415784225,5334822493110,(-1152936525575),82697365510,116169326200,19550437240,1362769556675,16458067784,43236499516]⟩,⟨[_fqr481,_fqr1,_fqr278,_fqr19,_fqr20,_fqr38,_fqr78,_fqr4,_fqr32,_fqr22,_fqr10,_fqr280,_fqr483,_fqr484,_fqr28,_fqr27,_fqr54],[42,3064232220,2497145280,2898696902,16457706942,16797052922,61770996,4200,3483284416,13979493045,44414178990,(-10432575427),753425022,1058375640,142415984,12415687935,90642510]⟩]
private theorem _fqk14:FQ.allOk 16 _fqc14=true:=by decide +kernel
@[reducible] private noncomputable def _fqc15:List FQ.C:=[⟨[_fqr481,_fqr1,_fqr278,_fqr19,_fqr20,_fqr38,_fqr78,_fqr4,_fqr32,_fqr22,_fqr10,_fqr280,_fqr483,_fqr484,_fqr28,_fqr27,_fqr55],[42,3064232220,2497145280,6524397302,23709107742,16797052922,61770996,4200,1670434216,13979493045,48039879390,(-10432575427),753425022,1058375640,142415984,12415687935,45321255]⟩,⟨[_fqr481,_fqr1,_fqr278,_fqr21,_fqr78,_fqr4,_fqr22,_fqr33,_fqr10,_fqr280,_fqr483,_fqr484,_fqr28,_fqr27,_fqr39,_fqr59,_fqr57],[158,11527349780,9394022720,23829440206,232376604,15800,52589521455,158902327696,44759864430,(-60212637045),2834313178,3981508360,11018896302,46706635565,42222631506,2045930940,237100841910]⟩,⟨[_fqr481,_fqr1,_fqr278,_fqr19,_fqr20,_fqr38,_fqr78,_fqr4,_fqr22,_fqr10,_fqr280,_fqr483,_fqr484,_fqr28,_fqr27,_fqr70,_fqr53],[1050,76605805500,62428632000,246323800380,676249404350,419926323050,1544274900,105000,349487326125,1242757840150,(-260814385675),18835625550,26459391000,3560399600,310392198375,4114516946,9481859554]⟩,⟨[_fqr481,_fqr1,_fqr278,_fqr21,_fqr78,_fqr4,_fqr22,_fqr33,_fqr10,_fqr280,_fqr483,_fqr484,_fqr28,_fqr27,_fqr39,_fqr70,_fqr57],[158,11527349780,9394022720,6218895406,232376604,15800,52589521455,144399526096,60816537630,(-57104893845),2834313178,3981508360,9465024702,46706635565,45330374706,2045930940,224410890510]⟩,⟨[_fqr481,_fqr1,_fqr278,_fqr19,_fqr2,_fqr20,_fqr38,_fqr71,_fqr78,_fqr4,_fqr72,_fqr9,_fqr10,_fqr280,_fqr483,_fqr484,_fqr73],[4,291831640,237823360,1765344815,998760961,7521081882,507446525,252525260,5882952,400,66357985,1145213015,6061549404,(-953545078),71754764,100797680,37233455]⟩,⟨[_fqr481,_fqr1,_fqr278,_fqr20,_fqr78,_fqr4,_fqr7,_fqr8,_fqr9,_fqr10,_fqr23,_fqr48,_fqr280,_fqr483,_fqr484,_fqr34,_fqr73],[12,875494920,713470080,8898362330,17648856,1200,1486107747,1403691243,3476847297,11310998302,1553871600,5358498350,(-3126067174),215264292,302393040,66357985,111700365]⟩,⟨[_fqr481,_fqr1,_fqr278,_fqr31,_fqr2,_fqr78,_fqr4,_fqr32,_fqr6,_fqr7,_fqr33,_fqr9,_fqr280,_fqr483,_fqr484,_fqr34,_fqr35],[4,291831640,237823360,255693688,3172500132,5882952,400,4585117884,148933820,590931780,3638750596,1626846180,(-2069568129),71754764,100797680,34530480,5103075084]⟩,⟨[_fqr481,_fqr1,_fqr278,_fqr19,_fqr2,_fqr20,_fqr38,_fqr78,_fqr4,_fqr32,_fqr22,_fqr10,_fqr280,_fqr483,_fqr484,_fqr27,_fqr40],[2,145915820,118911680,352012610,284831968,2174810806,295465890,2941476,200,258978600,665690145,3069494742,(-483225879),35877382,50398840,591223235,25897860]⟩,⟨[_fqr481,_fqr1,_fqr278,_fqr19,_fqr2,_fqr20,_fqr38,_fqr78,_fqr4,_fqr32,_fqr22,_fqr10,_fqr280,_fqr483,_fqr484,_fqr27,_fqr51],[2,145915820,118911680,1517416310,284831968,2174810806,295465890,2941476,200,258978600,665690145,3069494742,(-483225879),35877382,50398840,591223235,25897860]⟩,⟨[_fqr481,_fqr1,_fqr278,_fqr2,_fqr20,_fqr38,_fqr78,_fqr4,_fqr32,_fqr22,_fqr10,_fqr280,_fqr483,_fqr484,_fqr27,_fqr50,_fqr52],[2,145915820,118911680,284831968,620939206,813423090,2941476,200,258978600,665690145,2033580342,(-483225879),35877382,50398840,591223235,36455290,25897860]⟩,⟨[_fqr481,_fqr1,_fqr278,_fqr19,_fqr20,_fqr38,_fqr71,_fqr78,_fqr4,_fqr22,_fqr10,_fqr280,_fqr483,_fqr484,_fqr27,_fqr49,_fqr53],[20,1459158200,1189116800,7485040725,17085603420,1207331960,4078579260,29414760,2000,6656901450,25773909100,(-4832258790),358773820,503988400,5912232350,61512979,197465621]⟩,⟨[_fqr481,_fqr1,_fqr278,_fqr19,_fqr2,_fqr20,_fqr38,_fqr78,_fqr4,_fqr32,_fqr22,_fqr10,_fqr280,_fqr483,_fqr484,_fqr27,_fqr54],[2,145915820,118911680,49870910,284831968,620939206,813423090,2941476,200,172652400,665690145,2033580342,(-483225879),35877382,50398840,591223235,4316310]⟩,⟨[_fqr481,_fqr1,_fqr278,_fqr19,_fqr2,_fqr20,_fqr38,_fqr78,_fqr4,_fqr32,_fqr22,_fqr10,_fqr280,_fqr483,_fqr484,_fqr27,_fqr55],[2,145915820,118911680,222523310,284831968,966244006,813423090,2941476,200,86326200,665690145,2206232742,(-483225879),35877382,50398840,591223235,2158155]⟩,⟨[_fqr481,_fqr1,_fqr278,_fqr2,_fqr20,_fqr78,_fqr4,_fqr6,_fqr7,_fqr9,_fqr10,_fqr280,_fqr483,_fqr484,_fqr49,_fqr57,_fqr51],[34,2480568940,2021498560,23747837256,25263037562,50005092,3400,1265937470,16418490530,19525977730,23175295414,(-8214839943),609915494,856780280,362576440,11654165000,77687180]⟩,⟨[_fqr481,_fqr1,_fqr278,_fqr2,_fqr20,_fqr38,_fqr78,_fqr4,_fqr6,_fqr7,_fqr9,_fqr10,_fqr280,_fqr483,_fqr484,_fqr57,_fqr61],[2,145915820,118911680,1579724968,693849786,259010600,2941476,200,74466910,813359090,1072369690,997665942,(-483225879),35877382,50398840,776935800,25897860]⟩,⟨[_fqr481,_fqr1,_fqr278,_fqr2,_fqr20,_fqr38,_fqr71,_fqr78,_fqr4,_fqr22,_fqr10,_fqr280,_fqr483,_fqr484,_fqr27,_fqr49,_fqr53],[50,3647895500,2972792000,11976065160,18761878230,23976443930,1214399280,73536900,5000,16642253625,52458707590,(-12080646975),896934550,1259971000,14780580875,303483262,343963238]⟩,⟨[_fqr481,_fqr1,_fqr278,_fqr19,_fqr2,_fqr20,_fqr78,_fqr4,_fqr6,_fqr7,_fqr9,_fqr10,_fqr280,_fqr483,_fqr484,_fqr57,_fqr54],[2,145915820,118911680,863294000,457484368,2247785386,2941476,200,74466910,295465890,813423090,2033580342,(-483225879),35877382,50398840,172652400,4316310]⟩,⟨[_fqr481,_fqr1,_fqr278,_fqr19,_fqr2,_fqr20,_fqr38,_fqr78,_fqr4,_fqr22,_fqr10,_fqr280,_fqr483,_fqr484,_fqr27,_fqr57,_fqr55],[2,145915820,118911680,222523310,371158168,966244006,813423090,2941476,200,665690145,2206232742,(-483225879),35877382,50398840,591223235,86326200,2158155]⟩,⟨[_fqr481,_fqr1,_fqr278,_fqr2,_fqr20,_fqr71,_fqr78,_fqr4,_fqr43,_fqr22,_fqr10,_fqr280,_fqr483,_fqr484,_fqr27,_fqr39,_fqr58],[2,145915820,118911680,284767968,1139024406,64000,2941476,200,424859190,665690145,2292622942,(-483225879),35877382,50398840,591223235,388435900,25897860]⟩,⟨[_fqr481,_fqr1,_fqr278,_fqr2,_fqr20,_fqr38,_fqr78,_fqr4,_fqr32,_fqr22,_fqr8,_fqr10,_fqr280,_fqr483,_fqr484,_fqr27,_fqr52],[2,145915820,118911680,248376678,620939206,776967800,2941476,200,258978600,647462500,36455290,2033580342,(-483225879),35877382,50398840,572995590,25897860]⟩,⟨[_fqr481,_fqr1,_fqr278,_fqr2,_fqr20,_fqr38,_fqr78,_fqr4,_fqr22,_fqr10,_fqr48,_fqr280,_fqr483,_fqr484,_fqr27,_fqr59,_fqr53],[22,1605074020,1308028480,3910087448,3229711446,8947653990,32356236,2200,7322591595,20569073852,3872138710,(-5315484669),394651202,554387240,6503455585,77693580,207182880]⟩,⟨[_fqr481,_fqr1,_fqr278,_fqr2,_fqr20,_fqr38,_fqr78,_fqr4,_fqr32,_fqr22,_fqr10,_fqr48,_fqr280,_fqr483,_fqr484,_fqr27,_fqr54],[2,145915820,118911680,284831968,521197386,813423090,2941476,200,172652400,665690145,1983709432,49870910,(-483225879),35877382,50398840,591223235,4316310]⟩,⟨[_fqr481,_fqr1,_fqr278,_fqr2,_fqr20,_fqr38,_fqr78,_fqr4,_fqr32,_fqr22,_fqr10,_fqr48,_fqr280,_fqr483,_fqr484,_fqr27,_fqr55],[2,145915820,118911680,284831968,521197386,813423090,2941476,200,86326200,665690145,1983709432,222523310,(-483225879),35877382,50398840,591223235,2158155]⟩,⟨[_fqr481,_fqr1,_fqr278,_fqr2,_fqr20,_fqr38,_fqr78,_fqr4,_fqr22,_fqr10,_fqr48,_fqr280,_fqr483,_fqr484,_fqr27,_fqr70,_fqr53],[2,145915820,118911680,284831968,357177606,813423090,2941476,200,665690145,1901699542,390859400,(-483225879),35877382,50398840,591223235,7769358,18128502]⟩,⟨[_fqr481,_fqr1,_fqr278,_fqr20,_fqr38,_fqr71,_fqr78,_fqr5,_fqr6,_fqr72,_fqr7,_fqr9,_fqr10,_fqr280,_fqr483,_fqr276,_fqr482],[86,6274380260,5113202240,92353063822,19346676992,2149477888,126483468,77738072,3202077130,2149477888,1360175382,29304763926,90965529762,(-13941588773),1542727426,8600,2167150120]⟩,⟨[_fqr481,_fqr1,_fqr278,_fqr19,_fqr20,_fqr21,_fqr78,_fqr4,_fqr5,_fqr22,_fqr10,_fqr23,_fqr303,_fqr485,_fqr486,_fqr27,_fqr28],[2,145915820,118911680,5991243305,39374026053,26475198347,2941476,200,51795720,665690145,8172524592,665690145,(-1555627569),35877382,50398840,591223235,665690145]⟩,⟨[_fqr481,_fqr1,_fqr278,_fqr20,_fqr21,_fqr38,_fqr71,_fqr78,_fqr4,_fqr43,_fqr22,_fqr10,_fqr303,_fqr485,_fqr486,_fqr27,_fqr34],[2,145915820,118911680,2148957438,492103832,86358200,258978600,2941476,200,209107690,665690145,2551537542,(-396899679),35877382,50398840,591223235,17265240]⟩,⟨[_fqr481,_fqr1,_fqr278,_fqr19,_fqr20,_fqr38,_fqr71,_fqr78,_fqr4,_fqr72,_fqr174,_fqr9,_fqr10,_fqr303,_fqr485,_fqr486,_fqr73],[4,291831640,237823360,766583854,5523559960,507446525,252525260,5882952,400,66357985,998760961,146452054,6061549404,(-953545078),71754764,100797680,37233455]⟩,⟨[_fqr481,_fqr1,_fqr278,_fqr20,_fqr78,_fqr4,_fqr72,_fqr7,_fqr8,_fqr9,_fqr10,_fqr23,_fqr48,_fqr305,_fqr487,_fqr73,_fqr486],[4,291831640,237823360,1992870330,5882952,400,66357985,1026233129,998760961,1158949099,3283707544,252525260,2272791340,953545078,71754764,37233455,100797680]⟩,⟨[_fqr489,_fqr315,_fqr2,_fqr78,_fqr132,_fqr13,_fqr5,_fqr416,_fqr22,_fqr88,_fqr335,_fqr276,_fqr122,_fqr490,_fqr108,_fqr133,_fqr277],[1,59455840,822132087,254074595,252603857,100,25897860,544215069,37233455,47008166,72957910,1359083818,665687145,17938691,918294002,39637784,25199420]⟩,⟨[_fqr489,_fqr315,_fqr2,_fqr78,_fqr132,_fqr13,_fqr5,_fqr416,_fqr22,_fqr88,_fqr335,_fqr276,_fqr122,_fqr280,_fqr306,_fqr277,_fqr108],[1,59455840,822132087,254074595,252603857,100,25897860,544215069,37233455,47008166,72957910,1359083818,665687145,14178289,17938691,25199420,918294002]⟩,⟨[_fqr489,_fqr315,_fqr2,_fqr78,_fqr132,_fqr13,_fqr5,_fqr416,_fqr22,_fqr88,_fqr122,_fqr280,_fqr306,_fqr345,_fqr108,_fqr127,_fqr277],[1,59455840,822132087,254074595,252603857,100,25897860,544215069,37233455,47008166,665687145,14178289,17938691,1359083818,918294002,(-72957910),25199420]⟩]
private theorem _fqk15:FQ.allOk 16 _fqc15=true:=by decide +kernel
@[reducible] private noncomputable def _fqc16:List FQ.C:=[⟨[_fqr489,_fqr315,_fqr2,_fqr78,_fqr132,_fqr13,_fqr5,_fqr416,_fqr22,_fqr88,_fqr122,_fqr280,_fqr306,_fqr108,_fqr346,_fqr129,_fqr277],[3,178367520,2466396261,762223785,757811571,300,77693580,1632645207,111700365,141024498,1997061435,42534867,53816073,2754882006,(-4004293544),72957910,75598260]⟩,⟨[_fqr489,_fqr315,_fqr2,_fqr78,_fqr132,_fqr13,_fqr5,_fqr416,_fqr22,_fqr88,_fqr122,_fqr280,_fqr306,_fqr108,_fqr347,_fqr348,_fqr277],[1,59455840,822132087,254074595,252603857,100,25897860,544215069,37233455,47008166,665687145,14178289,17938691,918294002,1286125908,72957910,25199420]⟩,⟨[_fqr489,_fqr2,_fqr78,_fqr13,_fqr5,_fqr416,_fqr22,_fqr335,_fqr276,_fqr122,_fqr351,_fqr143,_fqr353,_fqr349,_fqr492,_fqr14,_fqr277],[8,16320304896,1527389046,800,207182880,4729785880,297867640,583663280,2139837772,7722393344,1515623142,5959871260,881273042,569706129,143509528,475646720,201595360]⟩,⟨[_fqr489,_fqr1,_fqr19,_fqr2,_fqr173,_fqr78,_fqr13,_fqr5,_fqr6,_fqr89,_fqr174,_fqr153,_fqr175,_fqr376,_fqr377,_fqr497,_fqr499],[18,1313242380,11982368610,17332292769,29123970,26473284,1800,466161480,670202190,7956406164,2013008223,1836486098,11835024455,9908317728,1070205120,322896438,453589560]⟩,⟨[_fqr489,_fqr1,_fqr315,_fqr19,_fqr2,_fqr78,_fqr132,_fqr13,_fqr5,_fqr6,_fqr122,_fqr376,_fqr396,_fqr486,_fqr282,_fqr515,_fqr65],[1,72957910,59455840,871285836,1787434255,254074595,252603857,100,25897860,37233455,712695311,550462096,14178289,17938691,25199420,918294002,665690145]⟩,⟨[_fqr489,_fqr1,_fqr315,_fqr19,_fqr2,_fqr78,_fqr132,_fqr13,_fqr5,_fqr88,_fqr376,_fqr396,_fqr486,_fqr282,_fqr325,_fqr417,_fqr523],[1,72957910,59455840,665687145,1074738944,254074595,252603857,100,25897860,712695311,550462096,14178289,17938691,25199420,47005166,37233455,918294002]⟩,⟨[_fqr489,_fqr1,_fqr315,_fqr2,_fqr78,_fqr132,_fqr13,_fqr5,_fqr6,_fqr376,_fqr411,_fqr482,_fqr412,_fqr413,_fqr65,_fqr60,_fqr414],[1,72957910,59455840,1074738944,254074595,252603857,100,25897860,37233455,550462096,14178289,17938691,25199420,1583981147,665690145,712695311,665687145]⟩,⟨[_fqr489,_fqr1,_fqr315,_fqr19,_fqr2,_fqr78,_fqr132,_fqr13,_fqr5,_fqr6,_fqr376,_fqr411,_fqr482,_fqr412,_fqr65,_fqr60,_fqr415],[1,72957910,59455840,1583981147,1074738944,254074595,252603857,100,25897860,37233455,550462096,14178289,17938691,25199420,665690145,712695311,918294002]⟩]
private theorem _fqk16:FQ.allOk 16 _fqc16=true:=by decide +kernel
@[reducible] private noncomputable def _fqc17:List FQ.C:=[⟨[_fqr102,_fqr103,_fqr31,_fqr21,_fqr104,_fqr3,_fqr13,_fqr6,_fqr105,_fqr7,_fqr89,_fqr106,_fqr16,_fqr107,_fqr108,_fqr109,_fqr110,_fqr111],[1,49234664,393192808,1615945489,28754150,388652040,100,60584976,28754150,183337855,924565393,44459767,1548815634,28556658,1016365774,12405517,390154836,4649607]⟩,⟨[_fqr102,_fqr103,_fqr21,_fqr112,_fqr3,_fqr13,_fqr105,_fqr121,_fqr89,_fqr106,_fqr16,_fqr122,_fqr107,_fqr108,_fqr109,_fqr120,_fqr60,_fqr123],[1,49234664,883809731,373002730,388652040,100,16574597,33403757,607357947,44459767,731309106,1611635,28556658,607612510,12405517,8813721,697120366,3365832]⟩,⟨[_fqr102,_fqr1,_fqr103,_fqr21,_fqr112,_fqr78,_fqr3,_fqr13,_fqr6,_fqr105,_fqr121,_fqr89,_fqr122,_fqr113,_fqr107,_fqr109,_fqr124,_fqr125],[2,88919534,98469328,2179115524,553149431,1589305867,2366609947,200,9579384,43559479,43559479,1407571923,1009215975,4649607,57113316,24811034,1029240740,1056751362]⟩,⟨[_fqr102,_fqr103,_fqr31,_fqr21,_fqr112,_fqr78,_fqr3,_fqr13,_fqr6,_fqr105,_fqr121,_fqr89,_fqr113,_fqr107,_fqr108,_fqr109,_fqr126,_fqr127],[2,98469328,20024765,3188331499,553149431,560065127,1337369207,200,9579384,43559479,43559479,1407571923,4649607,57113316,1029240740,24811034,(-1090649652),(-88919534)]⟩,⟨[_fqr102,_fqr103,_fqr31,_fqr21,_fqr112,_fqr78,_fqr3,_fqr13,_fqr6,_fqr105,_fqr121,_fqr89,_fqr113,_fqr107,_fqr108,_fqr109,_fqr128,_fqr129],[6,295407984,60074295,9564994497,1659448293,1680195381,4012107621,600,28738152,130678437,130678437,4222715769,13948821,171339948,3087722220,74433102,(-3183029422),88919534]⟩,⟨[_fqr102,_fqr103,_fqr31,_fqr2,_fqr21,_fqr3,_fqr13,_fqr6,_fqr105,_fqr7,_fqr121,_fqr89,_fqr113,_fqr107,_fqr108,_fqr109,_fqr130,_fqr131],[2,98469328,20024765,560065127,3188331499,777304080,200,9579384,43559479,553149431,43559479,1960721354,4649607,57113316,1029240740,24811034,1001730118,88919534]⟩,⟨[_fqr102,_fqr103,_fqr31,_fqr2,_fqr20,_fqr104,_fqr3,_fqr132,_fqr13,_fqr5,_fqr6,_fqr121,_fqr106,_fqr16,_fqr135,_fqr107,_fqr136,_fqr109],[20,984693280,635842440,9125216768,3026746724,6271275908,172005904,7601034896,2000,575083000,1211699520,4941516920,889195340,12747267376,234864343,571133160,11212792828,248110340]⟩,⟨[_fqr102,_fqr103,_fqr31,_fqr2,_fqr20,_fqr104,_fqr3,_fqr132,_fqr13,_fqr5,_fqr6,_fqr121,_fqr106,_fqr16,_fqr135,_fqr107,_fqr136,_fqr134],[20,984693280,635842440,9125216768,3026746724,6271275908,172005904,7601034896,2000,575083000,1211699520,4941516920,889195340,12747267376,482974683,571133160,11212792828,248110340]⟩,⟨[_fqr102,_fqr103,_fqr31,_fqr2,_fqr20,_fqr104,_fqr3,_fqr132,_fqr13,_fqr5,_fqr6,_fqr121,_fqr106,_fqr16,_fqr24,_fqr137,_fqr134,_fqr136],[20,984693280,635842440,9125216768,3026746724,6271275908,172005904,7601034896,2000,575083000,1211699520,4941516920,889195340,12747267376,2196374163,571133160,248110340,11212792828]⟩,⟨[_fqr102,_fqr103,_fqr31,_fqr2,_fqr20,_fqr104,_fqr3,_fqr132,_fqr13,_fqr5,_fqr6,_fqr121,_fqr24,_fqr137,_fqr140,_fqr136,_fqr127,_fqr134],[20,984693280,635842440,9125216768,3026746724,6271275908,172005904,7601034896,2000,575083000,1211699520,4941516920,2196374163,571133160,12747267376,11212792828,(-889195340),248110340]⟩,⟨[_fqr102,_fqr103,_fqr31,_fqr2,_fqr20,_fqr104,_fqr3,_fqr132,_fqr13,_fqr5,_fqr6,_fqr121,_fqr24,_fqr137,_fqr136,_fqr128,_fqr129,_fqr134],[60,2954079840,1907527320,27375650304,9080240172,18813827724,516017712,22803104688,6000,1725249000,3635098560,14824550760,6589122489,1713399480,33638378484,(-37352606788),889195340,744331020]⟩,⟨[_fqr102,_fqr103,_fqr31,_fqr2,_fqr20,_fqr104,_fqr3,_fqr132,_fqr13,_fqr5,_fqr6,_fqr121,_fqr24,_fqr137,_fqr136,_fqr130,_fqr131,_fqr134],[20,984693280,635842440,9125216768,3026746724,6271275908,172005904,7601034896,2000,575083000,1211699520,4941516920,2196374163,571133160,11212792828,11858072036,889195340,248110340]⟩,⟨[_fqr102,_fqr103,_fqr21,_fqr78,_fqr3,_fqr13,_fqr105,_fqr22,_fqr88,_fqr121,_fqr106,_fqr122,_fqr143,_fqr144,_fqr149,_fqr146,_fqr86,_fqr134],[4,196938656,3656556604,5513527524,7068135684,400,115016600,242339904,2135180544,115016600,177839068,557028208,1935663656,569180096,3698261572,114226632,893541753,49622068]⟩,⟨[_fqr102,_fqr103,_fqr21,_fqr78,_fqr3,_fqr13,_fqr105,_fqr22,_fqr88,_fqr121,_fqr106,_fqr122,_fqr143,_fqr144,_fqr149,_fqr150,_fqr151,_fqr134],[4,196938656,3656556604,5513527524,7068135684,400,115016600,242339904,2135180544,115016600,177839068,557028208,1935663656,569180096,3698261572,550861857,114226632,49622068]⟩,⟨[_fqr102,_fqr103,_fqr21,_fqr78,_fqr3,_fqr13,_fqr105,_fqr22,_fqr88,_fqr121,_fqr106,_fqr122,_fqr143,_fqr144,_fqr149,_fqr152,_fqr137,_fqr134],[4,196938656,3656556604,5513527524,7068135684,400,115016600,242339904,2135180544,115016600,177839068,557028208,1935663656,569180096,3698261572,550861857,114226632,49622068]⟩,⟨[_fqr102,_fqr1,_fqr31,_fqr2,_fqr21,_fqr3,_fqr132,_fqr13,_fqr5,_fqr22,_fqr88,_fqr16,_fqr153,_fqr14,_fqr158,_fqr154,_fqr159,_fqr157],[6,266758602,190752732,516384641,1339202674,1369426269,962485971,600,172524900,363509856,3720345516,8042538742,196545215,295407984,2803198207,171339948,2803198207,74433102]⟩,⟨[_fqr102,_fqr1,_fqr31,_fqr2,_fqr21,_fqr3,_fqr132,_fqr13,_fqr5,_fqr22,_fqr88,_fqr16,_fqr153,_fqr14,_fqr154,_fqr159,_fqr158,_fqr157],[6,266758602,190752732,516384641,1339202674,1369426269,962485971,600,172524900,363509856,3720345516,8042538742,196545215,295407984,171339948,2803198207,2803198207,74433102]⟩,⟨[_fqr102,_fqr1,_fqr31,_fqr2,_fqr21,_fqr3,_fqr132,_fqr13,_fqr5,_fqr22,_fqr88,_fqr16,_fqr153,_fqr167,_fqr163,_fqr164,_fqr159,_fqr166],[6,266758602,190752732,516384641,1339202674,1369426269,962485971,600,172524900,363509856,3720345516,8042538742,196545215,2803198207,295407984,171339948,2803198207,74433102]⟩,⟨[_fqr102,_fqr1,_fqr31,_fqr2,_fqr21,_fqr3,_fqr132,_fqr13,_fqr5,_fqr22,_fqr88,_fqr16,_fqr153,_fqr163,_fqr164,_fqr159,_fqr167,_fqr166],[6,266758602,190752732,516384641,1339202674,1369426269,962485971,600,172524900,363509856,3720345516,8042538742,196545215,295407984,171339948,2803198207,2803198207,74433102]⟩,⟨[_fqr102,_fqr1,_fqr31,_fqr2,_fqr21,_fqr3,_fqr132,_fqr13,_fqr5,_fqr22,_fqr88,_fqr153,_fqr125,_fqr163,_fqr169,_fqr159,_fqr171,_fqr166],[6,266758602,190752732,516384641,1339202674,1369426269,962485971,600,172524900,363509856,3720345516,196545215,3170254086,295407984,171339948,2803198207,2803198207,74433102]⟩,⟨[_fqr102,_fqr1,_fqr20,_fqr78,_fqr132,_fqr13,_fqr5,_fqr22,_fqr121,_fqr16,_fqr122,_fqr199,_fqr200,_fqr201,_fqr75,_fqr14,_fqr202,_fqr134],[4,177839068,4330850108,2247551960,393104536,400,115016600,242339904,826743448,2949039756,1577359304,1704527792,1443563372,(-2531271240),727987507,196938656,114226632,49622068]⟩,⟨[_fqr102,_fqr1,_fqr103,_fqr31,_fqr2,_fqr3,_fqr132,_fqr13,_fqr5,_fqr6,_fqr7,_fqr121,_fqr16,_fqr199,_fqr201,_fqr77,_fqr157,_fqr203],[2,88919534,98469328,12331646,1791071342,405222825,269576059,200,57508300,121169952,4363273974,1948576350,2942906534,51252598,(-1999828948),57113316,24811034,2196374163]⟩,⟨[_fqr102,_fqr1,_fqr103,_fqr31,_fqr20,_fqr104,_fqr78,_fqr132,_fqr13,_fqr5,_fqr6,_fqr121,_fqr201,_fqr125,_fqr204,_fqr77,_fqr157,_fqr205],[4,177839068,196938656,127168488,3084608724,14625492,585413664,2140021824,400,115016600,242339904,988303384,(-1002928876),107644972,749182255,114226632,49622068,3099074224]⟩,⟨[_fqr102,_fqr1,_fqr19,_fqr2,_fqr20,_fqr78,_fqr132,_fqr13,_fqr5,_fqr22,_fqr121,_fqr16,_fqr199,_fqr201,_fqr206,_fqr14,_fqr26,_fqr207],[20,889195340,6443233148,2218147084,2218947044,6907069684,521959308,2000,575083000,1211699520,4133717240,11858072036,7079075588,(-11212792828),2196374163,984693280,571133160,248110340]⟩,⟨[_fqr102,_fqr1,_fqr103,_fqr20,_fqr104,_fqr78,_fqr13,_fqr5,_fqr22,_fqr121,_fqr16,_fqr199,_fqr201,_fqr210,_fqr17,_fqr166,_fqr211,_fqr212],[4,177839068,196938656,783026964,65226916,1655424576,400,115016600,242339904,826743448,2880470740,1605016368,(-2496986732),481679527,114226632,49622068,1477847880,1053800936]⟩,⟨[_fqr102,_fqr1,_fqr103,_fqr19,_fqr2,_fqr3,_fqr132,_fqr13,_fqr5,_fqr22,_fqr121,_fqr122,_fqr201,_fqr125,_fqr210,_fqr17,_fqr166,_fqr213],[12,533517204,590815968,2365677880,12638652540,1519018660,3144805820,1200,345049800,727019712,2480230344,4331892244,(-2480230344),1380047484,609916939,342679896,148866204,7079075588]⟩,⟨[_fqr102,_fqr1,_fqr2,_fqr3,_fqr13,_fqr105,_fqr88,_fqr121,_fqr122,_fqr214,_fqr201,_fqr215,_fqr125,_fqr216,_fqr14,_fqr151,_fqr217,_fqr218],[36,1600551612,12602599560,13991473440,3600,489884616,1853991672,6459183952,20527236412,18455544268,52123657388,7333406392,49446662220,(-9319874985),1772447904,1028039688,446598612,545264784]⟩,⟨[_fqr102,_fqr1,_fqr19,_fqr2,_fqr3,_fqr13,_fqr22,_fqr201,_fqr125,_fqr216,_fqr14,_fqr151,_fqr217,_fqr27,_fqr230,_fqr231,_fqr60,_fqr232],[4,177839068,1687575664,2450108712,1554608160,400,1482455076,2596738686,7306980096,(-895911657),196938656,114226632,49622068,1240115172,2021655686,57508300,6463781956,3836399838]⟩,⟨[_fqr102,_fqr1,_fqr31,_fqr20,_fqr21,_fqr3,_fqr13,_fqr22,_fqr201,_fqr125,_fqr216,_fqr14,_fqr151,_fqr217,_fqr27,_fqr230,_fqr231,_fqr233],[20,889195340,68290118440,116559339856,148878249636,7773040800,2000,7412275380,108893689380,228354892380,(-42843556665),984693280,571133160,248110340,6200575860,67654276000,4123941338,7672799676]⟩,⟨[_fqr102,_fqr1,_fqr3,_fqr13,_fqr22,_fqr201,_fqr125,_fqr216,_fqr14,_fqr151,_fqr217,_fqr27,_fqr234,_fqr235,_fqr60,_fqr236,_fqr237,_fqr238],[1,44459767,388652040,100,370613769,608182164,1744740009,(-239419348),49234664,28556658,12405517,310028793,608182164,1349409702,1007763325,1184572206,28754150,636848735]⟩,⟨[_fqr102,_fqr1,_fqr2,_fqr3,_fqr13,_fqr22,_fqr201,_fqr125,_fqr14,_fqr151,_fqr217,_fqr27,_fqr234,_fqr231,_fqr235,_fqr60,_fqr236,_fqr239],[1,44459767,497610992,388652040,100,370613769,201228843,930833367,49234664,28556658,12405517,310028793,57458093,14377075,511144131,1558487396,83124064,895911657]⟩,⟨[_fqr102,_fqr1,_fqr31,_fqr21,_fqr3,_fqr13,_fqr6,_fqr201,_fqr215,_fqr125,_fqr216,_fqr14,_fqr151,_fqr217,_fqr231,_fqr63,_fqr240,_fqr65],[4,177839068,127168488,850346920,1554608160,400,242339904,1317938740,3300455632,4749380204,(-895911657),196938656,114226632,49622068,57508300,(-7588387492),742855740,2964910152]⟩]
private theorem _fqk17:FQ.allOk 17 _fqc17=true:=by decide +kernel
@[reducible] private noncomputable def _fqc18:List FQ.C:=[⟨[_fqr102,_fqr1,_fqr31,_fqr2,_fqr104,_fqr13,_fqr22,_fqr201,_fqr125,_fqr216,_fqr14,_fqr151,_fqr217,_fqr27,_fqr249,_fqr60,_fqr228,_fqr239],[4,177839068,2427500488,6305048872,332289076,400,1482455076,(-907372076),298758572,773071455,196938656,114226632,49622068,1240115172,57508300,7613947956,1554608160,6675932448]⟩,⟨[_fqr102,_fqr1,_fqr19,_fqr20,_fqr3,_fqr13,_fqr22,_fqr122,_fqr214,_fqr201,_fqr125,_fqr216,_fqr14,_fqr151,_fqr217,_fqr27,_fqr259,_fqr260],[12,533517204,1668117776,10078719024,4663824480,1200,4447365228,29470064892,12273463676,33101407572,23449468612,(-4412983971),590815968,342679896,148866204,3720345516,5444232456,345049800]⟩,⟨[_fqr102,_fqr1,_fqr103,_fqr2,_fqr3,_fqr13,_fqr105,_fqr88,_fqr121,_fqr122,_fqr214,_fqr201,_fqr215,_fqr125,_fqr152,_fqr261,_fqr218,_fqr134],[36,1600551612,1772447904,12602599560,13991473440,3600,489884616,1853991672,6459183952,20527236412,18455544268,52123657388,7333406392,49446662220,9319874985,1028039688,545264784,446598612]⟩,⟨[_fqr102,_fqr1,_fqr103,_fqr20,_fqr21,_fqr3,_fqr13,_fqr22,_fqr214,_fqr201,_fqr215,_fqr125,_fqr152,_fqr261,_fqr27,_fqr230,_fqr231,_fqr134],[4,177839068,196938656,3004084564,977515408,1554608160,400,1482455076,435012114,2187962968,2122587778,4749380204,895911657,114226632,1240115172,307843626,57508300,49622068]⟩,⟨[_fqr102,_fqr1,_fqr103,_fqr31,_fqr3,_fqr13,_fqr22,_fqr122,_fqr214,_fqr201,_fqr215,_fqr262,_fqr125,_fqr152,_fqr261,_fqr27,_fqr249,_fqr134],[4,177839068,196938656,2127681408,1554608160,400,1482455076,1593202660,211805396,60333188,1505186324,840608172,4749380204,895911657,114226632,1240115172,57508300,49622068]⟩,⟨[_fqr102,_fqr1,_fqr103,_fqr19,_fqr20,_fqr3,_fqr13,_fqr22,_fqr122,_fqr214,_fqr201,_fqr125,_fqr152,_fqr261,_fqr27,_fqr259,_fqr260,_fqr134],[12,533517204,590815968,1668117776,10078719024,4663824480,1200,4447365228,29470064892,12273463676,33101407572,23449468612,4412983971,342679896,3720345516,5444232456,345049800,148866204]⟩,⟨[_fqr102,_fqr1,_fqr103,_fqr2,_fqr3,_fqr13,_fqr105,_fqr88,_fqr121,_fqr122,_fqr214,_fqr201,_fqr215,_fqr125,_fqr137,_fqr263,_fqr218,_fqr134],[36,1600551612,1772447904,12602599560,13991473440,3600,489884616,1853991672,6459183952,20527236412,18455544268,52123657388,7333406392,49446662220,1028039688,9319874985,545264784,446598612]⟩,⟨[_fqr102,_fqr1,_fqr103,_fqr20,_fqr21,_fqr3,_fqr13,_fqr22,_fqr201,_fqr215,_fqr125,_fqr137,_fqr263,_fqr27,_fqr230,_fqr234,_fqr231,_fqr134],[4,177839068,196938656,4744133020,687507332,1554608160,400,1482455076,1317938740,2557599892,4749380204,114226632,895911657,1240115172,452847664,290008076,57508300,49622068]⟩,⟨[_fqr102,_fqr1,_fqr103,_fqr31,_fqr3,_fqr13,_fqr22,_fqr122,_fqr214,_fqr201,_fqr215,_fqr262,_fqr125,_fqr137,_fqr263,_fqr27,_fqr249,_fqr134],[4,177839068,196938656,2127681408,1554608160,400,1482455076,1593202660,211805396,60333188,1505186324,840608172,4749380204,114226632,895911657,1240115172,57508300,49622068]⟩,⟨[_fqr102,_fqr1,_fqr103,_fqr19,_fqr20,_fqr3,_fqr13,_fqr22,_fqr122,_fqr214,_fqr201,_fqr125,_fqr137,_fqr263,_fqr27,_fqr259,_fqr260,_fqr134],[12,533517204,590815968,1668117776,10078719024,4663824480,1200,4447365228,29470064892,12273463676,33101407572,23449468612,342679896,4412983971,3720345516,5444232456,345049800,148866204]⟩,⟨[_fqr102,_fqr103,_fqr19,_fqr2,_fqr20,_fqr78,_fqr132,_fqr13,_fqr5,_fqr22,_fqr121,_fqr199,_fqr201,_fqr126,_fqr127,_fqr26,_fqr207,_fqr264],[20,984693280,6443233148,2218147084,2218947044,6907069684,521959308,2000,575083000,1211699520,4133717240,7079075588,(-11212792828),(-12747267376),(-889195340),571133160,248110340,2196374163]⟩,⟨[_fqr102,_fqr19,_fqr2,_fqr20,_fqr78,_fqr132,_fqr13,_fqr5,_fqr22,_fqr121,_fqr199,_fqr201,_fqr126,_fqr127,_fqr26,_fqr207,_fqr265,_fqr14],[20,6443233148,2218147084,2218947044,6907069684,521959308,2000,575083000,1211699520,4133717240,7079075588,(-11212792828),(-12747267376),(-889195340),571133160,248110340,2196374163,984693280]⟩,⟨[_fqr102,_fqr103,_fqr19,_fqr3,_fqr13,_fqr105,_fqr121,_fqr122,_fqr214,_fqr201,_fqr215,_fqr126,_fqr127,_fqr26,_fqr207,_fqr266,_fqr60,_fqr218],[4,196938656,1400288840,1554608160,400,54431624,786353464,949181564,2119282388,5928850204,677490216,5316234512,(-177839068),114226632,49622068,1035541665,2018286064,60584976]⟩,⟨[_fqr102,_fqr103,_fqr31,_fqr20,_fqr21,_fqr3,_fqr13,_fqr22,_fqr201,_fqr215,_fqr126,_fqr127,_fqr26,_fqr207,_fqr266,_fqr27,_fqr230,_fqr231],[4,196938656,870024228,3874108792,107491180,1554608160,400,1482455076,1317938740,2557599892,4571541136,(-177839068),114226632,49622068,895911657,1240115172,742855740,57508300]⟩,⟨[_fqr102,_fqr103,_fqr31,_fqr104,_fqr3,_fqr13,_fqr22,_fqr214,_fqr201,_fqr126,_fqr127,_fqr26,_fqr207,_fqr266,_fqr60,_fqr27,_fqr267,_fqr249],[4,196938656,3090427276,332289076,1554608160,400,1482455076,2225310816,5768560372,4571541136,(-177839068),114226632,49622068,895911657,8576693824,1240115172,962745868,57508300]⟩,⟨[_fqr102,_fqr103,_fqr19,_fqr20,_fqr3,_fqr13,_fqr22,_fqr122,_fqr214,_fqr201,_fqr126,_fqr127,_fqr26,_fqr207,_fqr266,_fqr27,_fqr259,_fqr260],[12,590815968,1668117776,10078719024,4663824480,1200,4447365228,29470064892,12273463676,33101407572,22915951408,(-533517204),342679896,148866204,4412983971,3720345516,5444232456,345049800]⟩,⟨[_fqr102,_fqr103,_fqr31,_fqr21,_fqr3,_fqr13,_fqr6,_fqr201,_fqr215,_fqr126,_fqr127,_fqr26,_fqr207,_fqr266,_fqr63,_fqr240,_fqr65,_fqr231],[4,196938656,127168488,850346920,1554608160,400,242339904,1317938740,3300455632,4571541136,(-177839068),114226632,49622068,895911657,(-7588387492),742855740,2964910152,57508300]⟩,⟨[_fqr102,_fqr103,_fqr19,_fqr2,_fqr20,_fqr78,_fqr132,_fqr13,_fqr5,_fqr22,_fqr121,_fqr199,_fqr201,_fqr128,_fqr129,_fqr26,_fqr207,_fqr272],[60,2954079840,19329699444,6654441252,6656841132,20721209052,1565877924,6000,1725249000,3635098560,12401151720,21237226764,(-33638378484),(-37352606788),889195340,1713399480,744331020,6589122489]⟩,⟨[_fqr102,_fqr19,_fqr2,_fqr3,_fqr132,_fqr13,_fqr5,_fqr6,_fqr121,_fqr214,_fqr199,_fqr215,_fqr128,_fqr129,_fqr26,_fqr207,_fqr273,_fqr14],[48,6976203440,20992496226,9548382726,2283397554,4800,1380199200,2908078848,11859640608,5090466476,3411758820,10731279342,3577454240,711356272,1370719584,595464816,(-1002365697),2363263872]⟩,⟨[_fqr102,_fqr103,_fqr20,_fqr21,_fqr3,_fqr13,_fqr105,_fqr22,_fqr121,_fqr122,_fqr214,_fqr201,_fqr215,_fqr128,_fqr129,_fqr26,_fqr207,_fqr274],[12,590815968,5395702272,6037994424,4663824480,1200,345049800,727019712,2480230344,3292142700,3328598364,7850614548,3244170168,8371665676,177839068,342679896,148866204,1652585571]⟩,⟨[_fqr102,_fqr103,_fqr19,_fqr2,_fqr3,_fqr132,_fqr13,_fqr5,_fqr6,_fqr7,_fqr121,_fqr214,_fqr201,_fqr215,_fqr130,_fqr131,_fqr26,_fqr207],[14,689285296,1070412332,5897124307,3195327961,2245800599,1400,402558100,848189664,5416490214,5264558582,1515502040,(-718052462),2093868967,100853550,622436738,399793212,173677238]⟩,⟨[_fqr275,_fqr1,_fqr278,_fqr279,_fqr19,_fqr20,_fqr38,_fqr3,_fqr4,_fqr5,_fqr121,_fqr9,_fqr10,_fqr280,_fqr281,_fqr282,_fqr283,_fqr218],[344,68368310960,18315536272,15590302912,140400878807,643721493024,70310843823,1303956768,39812848944,5752672698,23411802070,62224804473,544090974944,(-99353200242),2259967168,6635468976,7662881360,3149784142]⟩,⟨[_fqr275,_fqr1,_fqr278,_fqr279,_fqr20,_fqr21,_fqr132,_fqr4,_fqr284,_fqr5,_fqr22,_fqr33,_fqr280,_fqr281,_fqr282,_fqr283,_fqr27,_fqr285],[2,397490180,106485676,90641296,22218091712,23447875112,7581144,231470052,8781482286,51758470,657508304,2183623814,(-3984907099),13139344,38578308,661298876,584257510,9442781162]⟩,⟨[_fqr275,_fqr1,_fqr278,_fqr279,_fqr19,_fqr20,_fqr38,_fqr3,_fqr4,_fqr284,_fqr22,_fqr10,_fqr280,_fqr281,_fqr282,_fqr283,_fqr27,_fqr286],[84,16694587560,4472398392,3806934432,18959139440,99102877956,11209247132,318408048,9721742184,10597110898,27615348768,132739085268,(-24240608701),551852448,1620288936,272167802,24538815420,1086927870]⟩,⟨[_fqr275,_fqr1,_fqr278,_fqr279,_fqr20,_fqr3,_fqr4,_fqr284,_fqr6,_fqr7,_fqr33,_fqr9,_fqr10,_fqr280,_fqr281,_fqr282,_fqr283,_fqr287],[212,42133959080,11287481656,9607977376,190713822276,803601264,24535825512,79940149246,7764584164,129968488232,15230593056,134680124340,135579275140,(-64516515829),1392770464,4089300648,2355818054,2743198910]⟩,⟨[_fqr275,_fqr1,_fqr278,_fqr279,_fqr20,_fqr38,_fqr3,_fqr4,_fqr22,_fqr9,_fqr10,_fqr280,_fqr281,_fqr282,_fqr283,_fqr27,_fqr288,_fqr289],[84,16694587560,4472398392,3806934432,82923156476,2586938119,318408048,9721742184,13694484306,13920864462,99859081366,(-24240608701),551852448,1620288936,272167802,10617950958,16440001951,1086927870]⟩,⟨[_fqr275,_fqr1,_fqr278,_fqr279,_fqr19,_fqr20,_fqr38,_fqr3,_fqr4,_fqr284,_fqr22,_fqr10,_fqr280,_fqr281,_fqr282,_fqr283,_fqr27,_fqr290],[84,16694587560,4472398392,3806934432,67870893590,99102877956,11209247132,318408048,9721742184,10597110898,27615348768,132739085268,(-24240608701),551852448,1620288936,272167802,24538815420,1086927870]⟩,⟨[_fqr275,_fqr1,_fqr278,_fqr279,_fqr19,_fqr20,_fqr38,_fqr3,_fqr4,_fqr284,_fqr22,_fqr10,_fqr280,_fqr281,_fqr282,_fqr283,_fqr27,_fqr291],[84,16694587560,4472398392,3806934432,2655221390,33887205756,32947804532,318408048,9721742184,10597110898,27615348768,89261970468,(-24240608701),551852448,1620288936,272167802,24538815420,1086927870]⟩,⟨[_fqr275,_fqr1,_fqr278,_fqr279,_fqr19,_fqr20,_fqr38,_fqr3,_fqr4,_fqr22,_fqr10,_fqr280,_fqr281,_fqr282,_fqr283,_fqr27,_fqr292,_fqr293],[9220,1832429729800,490898966360,417856374560,2126209355150,5560470918940,3600756638440,34949073840,1067076939720,3031113281440,10718037235420,(-2676352528325),60572375840,177845999880,37702228720,2693427121100,32880003902,86423269448]⟩,⟨[_fqr275,_fqr1,_fqr278,_fqr279,_fqr19,_fqr20,_fqr38,_fqr3,_fqr4,_fqr284,_fqr22,_fqr10,_fqr280,_fqr281,_fqr282,_fqr283,_fqr27,_fqr294],[84,16694587560,4472398392,3806934432,6278314290,33887205756,32947804532,318408048,9721742184,6974017998,27615348768,89261970468,(-24240608701),551852448,1620288936,272167802,24538815420,181154645]⟩,⟨[_fqr275,_fqr1,_fqr278,_fqr279,_fqr19,_fqr20,_fqr38,_fqr3,_fqr4,_fqr284,_fqr22,_fqr10,_fqr280,_fqr281,_fqr282,_fqr283,_fqr27,_fqr295],[168,33389175120,8944796784,7613868864,27049000180,96759154712,65895609064,636816096,19443484368,6701850196,55230697536,193016312536,(-48481217402),1103704896,3240577872,544335604,49077630840,181154645]⟩,⟨[_fqr275,_fqr1,_fqr278,_fqr279,_fqr21,_fqr3,_fqr4,_fqr22,_fqr33,_fqr10,_fqr280,_fqr281,_fqr282,_fqr283,_fqr27,_fqr288,_fqr292,_fqr300],[316,62803448440,16824736808,14321324768,44392220442,1197820752,36572268216,103886312032,314887959458,92414721460,(-132644139507),2076016352,6095372664,21750508452,92312686580,82493224560,4088919130,470349471068]⟩]
private theorem _fqk18:FQ.allOk 17 _fqc18=true:=by decide +kernel
@[reducible] private noncomputable def _fqc19:List FQ.C:=[⟨[_fqr275,_fqr1,_fqr278,_fqr279,_fqr19,_fqr20,_fqr38,_fqr3,_fqr4,_fqr22,_fqr10,_fqr280,_fqr281,_fqr282,_fqr283,_fqr27,_fqr301,_fqr293],[4200,834729378000,223619919600,190346721600,1009744396605,2754071377600,1647390226600,15920402400,486087109200,1380767438400,4992954068300,(-1212030435050),27592622400,81014446800,13608390100,1226940771000,16440001951,37906391549]⟩,⟨[_fqr275,_fqr1,_fqr278,_fqr279,_fqr21,_fqr3,_fqr4,_fqr22,_fqr33,_fqr10,_fqr280,_fqr281,_fqr282,_fqr283,_fqr27,_fqr288,_fqr301,_fqr300],[316,62803448440,16824736808,14321324768,9196460842,1197820752,36572268216,103886312032,285903216258,124504972860,(-126433123107),2076016352,6095372664,18645000252,92312686580,88704240960,4088919130,444987820768]⟩,⟨[_fqr275,_fqr1,_fqr278,_fqr279,_fqr19,_fqr2,_fqr20,_fqr38,_fqr3,_fqr4,_fqr105,_fqr121,_fqr9,_fqr10,_fqr280,_fqr281,_fqr282,_fqr218],[4,794980360,212971352,181282592,1377133479,955104331,6996475610,873097273,15162288,462940104,66891543,250018528,756861831,6060098500,(-1110846313),26278688,77156616,36625397]⟩,⟨[_fqr275,_fqr1,_fqr278,_fqr279,_fqr19,_fqr2,_fqr20,_fqr38,_fqr3,_fqr4,_fqr121,_fqr9,_fqr10,_fqr280,_fqr281,_fqr282,_fqr302,_fqr218],[4,794980360,212971352,181282592,1555510927,419971987,7531607954,204181843,15162288,462940104,517584700,355512573,6595230844,(-1200035037),26278688,77156616,22297181,36625397]⟩,⟨[_fqr275,_fqr1,_fqr278,_fqr279,_fqr31,_fqr2,_fqr3,_fqr4,_fqr284,_fqr6,_fqr7,_fqr33,_fqr9,_fqr280,_fqr281,_fqr282,_fqr302,_fqr285],[6,1192470540,319457028,271923888,337076074,4810353228,22743432,694410156,6918945396,219752382,839541624,5546603922,2392295724,(-3357629197),39418032,115734924,51758470,7695322446]⟩,⟨[_fqr275,_fqr1,_fqr278,_fqr279,_fqr19,_fqr2,_fqr20,_fqr38,_fqr3,_fqr4,_fqr284,_fqr22,_fqr10,_fqr280,_fqr281,_fqr282,_fqr27,_fqr286],[4,794980360,212971352,181282592,734331334,544335604,4408135748,559694416,15162288,462940104,517584700,1315016608,6165384364,(-1128393957),26278688,77156616,1168515020,51758470]⟩,⟨[_fqr275,_fqr1,_fqr278,_fqr279,_fqr19,_fqr2,_fqr20,_fqr38,_fqr3,_fqr4,_fqr284,_fqr22,_fqr10,_fqr280,_fqr281,_fqr282,_fqr27,_fqr290],[4,794980360,212971352,181282592,3063462484,544335604,4408135748,559694416,15162288,462940104,517584700,1315016608,6165384364,(-1128393957),26278688,77156616,1168515020,51758470]⟩,⟨[_fqr275,_fqr1,_fqr278,_fqr279,_fqr2,_fqr20,_fqr38,_fqr3,_fqr4,_fqr284,_fqr22,_fqr10,_fqr280,_fqr281,_fqr282,_fqr27,_fqr50,_fqr291],[4,794980360,212971352,181282592,544335604,1302627548,1594863816,15162288,462940104,517584700,1315016608,4095045564,(-1128393957),26278688,77156616,1168515020,42045716,51758470]⟩,⟨[_fqr275,_fqr1,_fqr278,_fqr279,_fqr19,_fqr2,_fqr20,_fqr38,_fqr3,_fqr4,_fqr22,_fqr10,_fqr280,_fqr281,_fqr282,_fqr27,_fqr288,_fqr293],[4,794980360,212971352,181282592,1510708384,544335604,2337796948,818486766,15162288,462940104,1315016608,4612630264,(-1128393957),26278688,77156616,1168515020,776377050,51758470]⟩,⟨[_fqr275,_fqr1,_fqr278,_fqr279,_fqr19,_fqr2,_fqr20,_fqr38,_fqr3,_fqr4,_fqr284,_fqr22,_fqr10,_fqr280,_fqr281,_fqr282,_fqr27,_fqr294],[12,2384941080,638914056,543847776,391447552,1633006812,3907882644,4784591448,45486864,1388820312,1035169400,3945049824,12285136692,(-3385181871),78836064,231469848,3505545060,25879235]⟩,⟨[_fqr275,_fqr1,_fqr278,_fqr279,_fqr19,_fqr2,_fqr20,_fqr38,_fqr3,_fqr4,_fqr284,_fqr22,_fqr10,_fqr280,_fqr281,_fqr282,_fqr27,_fqr295],[24,4769882160,1277828112,1087695552,2853233904,3266013624,11956442888,9569182896,90973728,2777640624,1035169400,7890099648,26640612184,(-6770363742),157672128,462939696,7011090120,25879235]⟩,⟨[_fqr275,_fqr1,_fqr278,_fqr279,_fqr2,_fqr20,_fqr3,_fqr4,_fqr6,_fqr7,_fqr9,_fqr10,_fqr280,_fqr281,_fqr282,_fqr287,_fqr300,_fqr290],[68,13514666120,3620512984,3081804064,47037900368,50490035060,257758896,7869981768,2490526996,32289555872,38500060272,46841023788,(-19182697269),446737696,1311662472,724631380,23291567500,155262610]⟩,⟨[_fqr275,_fqr1,_fqr278,_fqr279,_fqr2,_fqr20,_fqr38,_fqr3,_fqr4,_fqr43,_fqr22,_fqr10,_fqr280,_fqr281,_fqr282,_fqr27,_fqr300,_fqr291],[4,794980360,212971352,181282592,1061920304,1302627548,1552818100,15162288,462940104,42045716,1315016608,4095045564,(-1128393957),26278688,77156616,1168515020,517584700,51758470]⟩,⟨[_fqr275,_fqr1,_fqr278,_fqr279,_fqr19,_fqr20,_fqr38,_fqr104,_fqr3,_fqr4,_fqr22,_fqr10,_fqr280,_fqr281,_fqr282,_fqr27,_fqr287,_fqr293],[20,3974901800,1064856760,906412960,7439042920,17132340780,1270439920,3982201140,75811440,2314700520,6575083040,25784829340,(-5641969785),131393440,385783080,5842575100,63026156,195766194]⟩,⟨[_fqr275,_fqr1,_fqr278,_fqr279,_fqr19,_fqr2,_fqr20,_fqr38,_fqr3,_fqr4,_fqr22,_fqr10,_fqr280,_fqr281,_fqr282,_fqr27,_fqr300,_fqr294],[12,2384941080,638914056,543847776,391447552,2668176212,3907882644,4784591448,45486864,1388820312,3945049824,12285136692,(-3385181871),78836064,231469848,3505545060,1035169400,25879235]⟩,⟨[_fqr275,_fqr1,_fqr278,_fqr279,_fqr19,_fqr2,_fqr20,_fqr38,_fqr3,_fqr4,_fqr22,_fqr10,_fqr280,_fqr281,_fqr282,_fqr27,_fqr300,_fqr295],[24,4769882160,1277828112,1087695552,2853233904,4301183024,11956442888,9569182896,90973728,2777640624,7890099648,26640612184,(-6770363742),157672128,462939696,7011090120,1035169400,25879235]⟩,⟨[_fqr275,_fqr1,_fqr278,_fqr279,_fqr20,_fqr104,_fqr3,_fqr4,_fqr22,_fqr8,_fqr9,_fqr10,_fqr280,_fqr281,_fqr282,_fqr27,_fqr288,_fqr289],[4,794980360,212971352,181282592,2886227272,128000,15162288,462940104,768825644,544207604,274087162,4612758264,(-1128393957),26278688,77156616,622324056,776313050,51758470]⟩,⟨[_fqr275,_fqr1,_fqr278,_fqr279,_fqr2,_fqr20,_fqr38,_fqr3,_fqr4,_fqr284,_fqr43,_fqr22,_fqr10,_fqr280,_fqr281,_fqr282,_fqr27,_fqr291],[4,794980360,212971352,181282592,544335604,1302627548,1552818100,15162288,462940104,517584700,42045716,1315016608,4095045564,(-1128393957),26278688,77156616,1168515020,51758470]⟩,⟨[_fqr275,_fqr1,_fqr278,_fqr279,_fqr19,_fqr2,_fqr20,_fqr38,_fqr3,_fqr4,_fqr22,_fqr10,_fqr280,_fqr281,_fqr282,_fqr27,_fqr292,_fqr293],[44,8744783960,2342684872,1994108512,8077644674,7540445744,22610258228,17543501976,166785168,5092341144,14465182688,49186178804,(-12412333527),289065568,848722776,12853665220,155275410,414067760]⟩,⟨[_fqr275,_fqr1,_fqr278,_fqr279,_fqr19,_fqr2,_fqr20,_fqr38,_fqr3,_fqr4,_fqr22,_fqr10,_fqr280,_fqr281,_fqr282,_fqr27,_fqr301,_fqr293],[4,794980360,212971352,181282592,811969039,544335604,2337796948,1594863816,15162288,462940104,1315016608,4612630264,(-1128393957),26278688,77156616,1168515020,15527541,36230929]⟩,⟨[_fqr275,_fqr1,_fqr278,_fqr279,_fqr20,_fqr104,_fqr3,_fqr5,_fqr6,_fqr105,_fqr7,_fqr9,_fqr10,_fqr48,_fqr280,_fqr281,_fqr276,_fqr277],[172,34184155480,9157768136,7795151456,184623877852,4270945444,651978384,180282976,6299568284,4270945444,78923864736,96007646512,144384759384,38441260996,(-34806688939),1129983584,19906424472,3317734488]⟩,⟨[_fqr275,_fqr1,_fqr278,_fqr279,_fqr19,_fqr20,_fqr38,_fqr3,_fqr4,_fqr105,_fqr121,_fqr74,_fqr33,_fqr9,_fqr10,_fqr303,_fqr304,_fqr277],[48,9539764320,2555656224,2175391104,9276270431,62973852128,8389519647,181947456,5555281248,1022450898,1022450898,73250794,8462963996,14686027713,53382972384,(-10107120820),315344256,925879392]⟩,⟨[_fqr275,_fqr1,_fqr278,_fqr279,_fqr19,_fqr20,_fqr38,_fqr104,_fqr3,_fqr4,_fqr105,_fqr174,_fqr9,_fqr10,_fqr305,_fqr306,_fqr218,_fqr277],[4,794980360,212971352,181282592,797056940,5586304004,498069481,250018528,15162288,462940104,66891543,955104331,176785292,6060098500,1110846313,26278688,36625397,77156616]⟩,⟨[_fqr275,_fqr1,_fqr278,_fqr31,_fqr2,_fqr78,_fqr132,_fqr4,_fqr5,_fqr6,_fqr318,_fqr313,_fqr315,_fqr282,_fqr60,_fqr65,_fqr324,_fqr288],[12,2384941080,638914056,17069536140,12858323196,3014389300,3059876164,1388820312,310550820,439504764,4935990025,78836064,543847776,231469848,8422886084,7890099648,21899951624,10949975812]⟩,⟨[_fqr275,_fqr1,_fqr278,_fqr31,_fqr2,_fqr78,_fqr132,_fqr4,_fqr6,_fqr318,_fqr313,_fqr315,_fqr282,_fqr60,_fqr65,_fqr324,_fqr288,_fqr292],[4,794980360,212971352,5431053030,1077082592,1349852900,1365015188,462940104,146501588,1990386475,26278688,181282592,77156616,1427402828,2630033216,10060435608,2959879004,51758470]⟩,⟨[_fqr275,_fqr1,_fqr278,_fqr31,_fqr2,_fqr78,_fqr132,_fqr4,_fqr6,_fqr318,_fqr313,_fqr315,_fqr282,_fqr60,_fqr65,_fqr324,_fqr288,_fqr301],[6,1192470540,319457028,8146579545,839246838,2283571700,2306315132,694410156,219752382,3050277800,39418032,271923888,115734924,1105934842,3945049824,14831861062,4698610856,77637705]⟩,⟨[_fqr275,_fqr1,_fqr278,_fqr31,_fqr2,_fqr3,_fqr4,_fqr89,_fqr318,_fqr313,_fqr315,_fqr282,_fqr316,_fqr60,_fqr325,_fqr326,_fqr218,_fqr327],[1,198745090,53242838,1153141566,757185541,3790572,115735026,2317723141,148227105,6569672,45320648,19289154,139923604,1721865895,1919007187,129396175,25879235,66891543]⟩,⟨[_fqr333,_fqr315,_fqr334,_fqr2,_fqr78,_fqr132,_fqr13,_fqr5,_fqr6,_fqr7,_fqr88,_fqr89,_fqr335,_fqr276,_fqr122,_fqr336,_fqr108,_fqr337],[1,53242838,45320648,573404288,71533148,75323720,115735026,25879235,36625397,1067351213,1185861636,538997881,198745090,967017477,234709379,6569672,732832024,19289154]⟩,⟨[_fqr333,_fqr315,_fqr334,_fqr19,_fqr2,_fqr78,_fqr132,_fqr13,_fqr5,_fqr22,_fqr88,_fqr335,_fqr276,_fqr122,_fqr336,_fqr108,_fqr133,_fqr338],[12,638914056,543847776,1404716584,3320143348,3014389300,3059876164,1388820312,310550820,439504764,7011090120,2384941080,15916192772,1411795964,78836064,10949975812,538997881,231469848]⟩,⟨[_fqr333,_fqr315,_fqr19,_fqr2,_fqr78,_fqr132,_fqr13,_fqr5,_fqr22,_fqr88,_fqr335,_fqr276,_fqr122,_fqr280,_fqr342,_fqr15,_fqr338,_fqr108],[12,638914056,1404716584,3320143348,3014389300,3059876164,1388820312,310550820,439504764,7011090120,2384941080,15916192772,1411795964,(-302489689),78836064,543847776,231469848,10949975812]⟩,⟨[_fqr333,_fqr315,_fqr334,_fqr19,_fqr2,_fqr78,_fqr132,_fqr13,_fqr5,_fqr22,_fqr88,_fqr122,_fqr280,_fqr342,_fqr345,_fqr108,_fqr127,_fqr338],[12,638914056,543847776,1404716584,3320143348,3014389300,3059876164,1388820312,310550820,439504764,7011090120,1411795964,(-302489689),78836064,15916192772,10949975812,(-2384941080),231469848]⟩,⟨[_fqr333,_fqr315,_fqr334,_fqr19,_fqr2,_fqr78,_fqr132,_fqr13,_fqr5,_fqr22,_fqr88,_fqr122,_fqr280,_fqr342,_fqr108,_fqr346,_fqr129,_fqr338],[12,638914056,543847776,1404716584,3320143348,3014389300,3059876164,1388820312,310550820,439504764,7011090120,1411795964,(-302489689),78836064,10949975812,(-15121212412),794980360,231469848]⟩]
private theorem _fqk19:FQ.allOk 17 _fqc19=true:=by decide +kernel
@[reducible] private noncomputable def _fqc20:List FQ.C:=[⟨[_fqr333,_fqr315,_fqr334,_fqr19,_fqr2,_fqr78,_fqr132,_fqr13,_fqr5,_fqr22,_fqr88,_fqr122,_fqr280,_fqr342,_fqr108,_fqr347,_fqr348,_fqr338],[12,638914056,543847776,1404716584,3320143348,3014389300,3059876164,1388820312,310550820,439504764,7011090120,1411795964,(-302489689),78836064,10949975812,13531251692,2384941080,231469848]⟩,⟨[_fqr333,_fqr334,_fqr19,_fqr2,_fqr78,_fqr132,_fqr13,_fqr5,_fqr22,_fqr88,_fqr335,_fqr276,_fqr122,_fqr349,_fqr350,_fqr14,_fqr338,_fqr108],[12,543847776,1404716584,3320143348,3014389300,3059876164,1388820312,310550820,439504764,7011090120,2384941080,15916192772,1411795964,538997881,78836064,638914056,231469848,10949975812]⟩,⟨[_fqr333,_fqr1,_fqr19,_fqr2,_fqr3,_fqr13,_fqr5,_fqr22,_fqr89,_fqr174,_fqr356,_fqr153,_fqr175,_fqr376,_fqr377,_fqr378,_fqr369,_fqr375],[2,397490180,469418758,2090046497,7581144,231470052,51758470,73250794,1077662570,45426225,(-143955944),150758504,1420348887,1394783322,106485676,90641296,13139344,38578308]⟩,⟨[_fqr333,_fqr1,_fqr315,_fqr19,_fqr2,_fqr78,_fqr132,_fqr13,_fqr5,_fqr6,_fqr376,_fqr411,_fqr15,_fqr412,_fqr361,_fqr60,_fqr65,_fqr415],[12,2384941080,638914056,13766488360,12858323196,3014389300,3059876164,1388820312,310550820,439504764,8368699932,(-302489689),543847776,78836064,231469848,8422886084,7890099648,10949975812]⟩,⟨[_fqr489,_fqr315,_fqr2,_fqr21,_fqr112,_fqr78,_fqr13,_fqr5,_fqr6,_fqr105,_fqr88,_fqr121,_fqr335,_fqr276,_fqr122,_fqr490,_fqr108,_fqr491],[4,237823360,5616314089,1573678755,3112185792,5882952,400,96846481,148933820,6744959,2642525703,6744959,291831640,3361544744,2669493539,71754764,2635780744,100797680]⟩,⟨[_fqr489,_fqr315,_fqr19,_fqr2,_fqr20,_fqr104,_fqr78,_fqr132,_fqr13,_fqr5,_fqr6,_fqr121,_fqr335,_fqr276,_fqr135,_fqr490,_fqr136,_fqr491],[5,297279200,3328435725,2618812714,1219183028,1645398431,2188666977,2181313287,500,129489300,186167275,1109483575,364789550,3122243082,134960981,89693455,2754882006,125997100]⟩,⟨[_fqr489,_fqr315,_fqr19,_fqr2,_fqr20,_fqr104,_fqr78,_fqr132,_fqr13,_fqr5,_fqr6,_fqr121,_fqr335,_fqr276,_fqr135,_fqr490,_fqr136,_fqr277],[5,297279200,3328435725,2618812714,1219183028,1645398431,2188666977,2181313287,500,129489300,186167275,1109483575,364789550,3122243082,260958081,89693455,2754882006,125997100]⟩,⟨[_fqr489,_fqr315,_fqr19,_fqr2,_fqr20,_fqr104,_fqr78,_fqr132,_fqr13,_fqr5,_fqr6,_fqr121,_fqr335,_fqr276,_fqr280,_fqr306,_fqr277,_fqr136],[5,297279200,3328435725,2618812714,1219183028,1645398431,2188666977,2181313287,500,129489300,186167275,1109483575,364789550,3122243082,530038446,89693455,125997100,2754882006]⟩,⟨[_fqr489,_fqr315,_fqr19,_fqr2,_fqr20,_fqr104,_fqr78,_fqr132,_fqr13,_fqr5,_fqr6,_fqr121,_fqr280,_fqr306,_fqr345,_fqr136,_fqr127,_fqr277],[5,297279200,3328435725,2618812714,1219183028,1645398431,2188666977,2181313287,500,129489300,186167275,1109483575,530038446,89693455,3122243082,2754882006,(-364789550),125997100]⟩,⟨[_fqr489,_fqr315,_fqr19,_fqr2,_fqr20,_fqr104,_fqr78,_fqr132,_fqr13,_fqr5,_fqr6,_fqr121,_fqr280,_fqr306,_fqr136,_fqr346,_fqr129,_fqr277],[15,891837600,9985307175,7856438142,3657549084,4936195293,6566000931,6543939861,1500,388467900,558501825,3328450725,1590115338,269080365,8264646018,(-9001939696),364789550,377991300]⟩,⟨[_fqr489,_fqr315,_fqr19,_fqr2,_fqr20,_fqr104,_fqr78,_fqr132,_fqr13,_fqr5,_fqr6,_fqr121,_fqr280,_fqr306,_fqr136,_fqr347,_fqr348,_fqr277],[5,297279200,3328435725,2618812714,1219183028,1645398431,2188666977,2181313287,500,129489300,186167275,1109483575,530038446,89693455,2754882006,2757453532,364789550,125997100]⟩,⟨[_fqr489,_fqr315,_fqr31,_fqr2,_fqr78,_fqr13,_fqr6,_fqr105,_fqr88,_fqr121,_fqr335,_fqr122,_fqr143,_fqr353,_fqr149,_fqr492,_fqr305,_fqr277],[2,118911680,666073580,4277866338,2941476,200,74466910,51795720,1175993130,51795720,145915820,2218432628,955008372,169189038,2137171782,35877382,435470865,50398840]⟩,⟨[_fqr489,_fqr315,_fqr31,_fqr2,_fqr78,_fqr13,_fqr6,_fqr105,_fqr88,_fqr121,_fqr335,_fqr122,_fqr143,_fqr353,_fqr149,_fqr354,_fqr281,_fqr277],[2,118911680,666073580,4277866338,2941476,200,74466910,51795720,1175993130,51795720,145915820,2218432628,955008372,169189038,2137171782,327838719,35877382,50398840]⟩,⟨[_fqr489,_fqr315,_fqr31,_fqr2,_fqr78,_fqr13,_fqr6,_fqr105,_fqr88,_fqr121,_fqr335,_fqr122,_fqr143,_fqr353,_fqr149,_fqr355,_fqr306,_fqr277],[2,118911680,666073580,4277866338,2941476,200,74466910,51795720,1175993130,51795720,145915820,2218432628,955008372,169189038,2137171782,327838719,35877382,50398840]⟩,⟨[_fqr489,_fqr1,_fqr2,_fqr78,_fqr132,_fqr13,_fqr5,_fqr416,_fqr22,_fqr88,_fqr276,_fqr122,_fqr153,_fqr14,_fqr494,_fqr493,_fqr159,_fqr282],[1,72957910,822132087,225718017,224247279,100,25897860,544215069,37233455,47008166,1286125908,665687145,28356578,59455840,459147001,17938691,459147001,25199420]⟩,⟨[_fqr489,_fqr1,_fqr2,_fqr78,_fqr132,_fqr13,_fqr5,_fqr416,_fqr22,_fqr88,_fqr276,_fqr122,_fqr153,_fqr14,_fqr493,_fqr159,_fqr494,_fqr282],[1,72957910,822132087,225718017,224247279,100,25897860,544215069,37233455,47008166,1286125908,665687145,28356578,59455840,17938691,459147001,459147001,25199420]⟩,⟨[_fqr489,_fqr1,_fqr19,_fqr2,_fqr78,_fqr132,_fqr13,_fqr5,_fqr22,_fqr88,_fqr276,_fqr122,_fqr153,_fqr14,_fqr493,_fqr159,_fqr494,_fqr282],[1,72957910,544215069,277917018,225718017,224247279,100,25897860,37233455,591223235,1286125908,121472076,28356578,59455840,17938691,459147001,459147001,25199420]⟩,⟨[_fqr489,_fqr1,_fqr2,_fqr78,_fqr132,_fqr13,_fqr5,_fqr416,_fqr22,_fqr88,_fqr276,_fqr122,_fqr153,_fqr496,_fqr363,_fqr495,_fqr159,_fqr412],[1,72957910,822132087,225718017,224247279,100,25897860,544215069,37233455,47008166,1286125908,665687145,28356578,459147001,59455840,17938691,459147001,25199420]⟩,⟨[_fqr489,_fqr1,_fqr2,_fqr78,_fqr132,_fqr13,_fqr5,_fqr416,_fqr22,_fqr88,_fqr276,_fqr122,_fqr153,_fqr363,_fqr495,_fqr159,_fqr496,_fqr412],[1,72957910,822132087,225718017,224247279,100,25897860,544215069,37233455,47008166,1286125908,665687145,28356578,59455840,17938691,459147001,459147001,25199420]⟩,⟨[_fqr489,_fqr1,_fqr19,_fqr2,_fqr78,_fqr132,_fqr13,_fqr5,_fqr22,_fqr88,_fqr276,_fqr122,_fqr153,_fqr363,_fqr495,_fqr159,_fqr496,_fqr412],[1,72957910,544215069,277917018,225718017,224247279,100,25897860,37233455,591223235,1286125908,121472076,28356578,59455840,17938691,459147001,459147001,25199420]⟩,⟨[_fqr489,_fqr1,_fqr19,_fqr2,_fqr78,_fqr132,_fqr13,_fqr5,_fqr22,_fqr88,_fqr276,_fqr122,_fqr153,_fqr363,_fqr497,_fqr159,_fqr498,_fqr412],[1,72957910,544215069,277917018,225718017,224247279,100,25897860,37233455,591223235,1286125908,121472076,28356578,59455840,17938691,459147001,459147001,25199420]⟩,⟨[_fqr489,_fqr1,_fqr20,_fqr78,_fqr132,_fqr13,_fqr5,_fqr6,_fqr121,_fqr276,_fqr122,_fqr199,_fqr200,_fqr201,_fqr303,_fqr14,_fqr506,_fqr277],[6,437747460,18136667811,8169227553,1832547515,600,155387160,223400730,1331380290,5687843614,7158050675,3163927805,5947248439,(-4495308095),1825495823,356735040,107632146,151196520]⟩,⟨[_fqr489,_fqr1,_fqr315,_fqr2,_fqr104,_fqr78,_fqr13,_fqr5,_fqr6,_fqr276,_fqr199,_fqr201,_fqr396,_fqr486,_fqr282,_fqr509,_fqr510,_fqr65],[8,583663280,475646720,875518208,829950388,6904208860,800,207182880,297867640,4148646964,3446221478,(-4276171866),826121623,143509528,201595360,8771718638,8991117544,5325521160]⟩,⟨[_fqr489,_fqr1,_fqr19,_fqr2,_fqr20,_fqr78,_fqr132,_fqr13,_fqr5,_fqr6,_fqr121,_fqr276,_fqr199,_fqr201,_fqr397,_fqr14,_fqr484,_fqr524],[5,364789550,4973834156,973414283,1219183028,3834065408,535914856,500,129489300,186167275,1109483575,2757453532,1645398431,(-2754882006),530038446,297279200,89693455,125997100]⟩,⟨[_fqr489,_fqr1,_fqr315,_fqr2,_fqr78,_fqr132,_fqr13,_fqr5,_fqr6,_fqr276,_fqr122,_fqr201,_fqr411,_fqr482,_fqr412,_fqr65,_fqr63,_fqr240],[5,364789550,297279200,5947248439,2188666977,2181313287,500,129489300,186167275,2757453532,3328435725,(-2754882006),530038446,89693455,125997100,3328450725,(-3438135178),(-2754882006)]⟩,⟨[_fqr489,_fqr1,_fqr315,_fqr20,_fqr78,_fqr132,_fqr13,_fqr5,_fqr416,_fqr276,_fqr122,_fqr201,_fqr411,_fqr482,_fqr412,_fqr417,_fqr326,_fqr525],[24,1750989840,1426940160,54565438864,20021198992,19985901280,2400,621548640,15976563480,22751374456,15976491480,(-17981232380),1354734853,430528584,604786080,893602920,17981232380,23788993756]⟩,⟨[_fqr489,_fqr1,_fqr315,_fqr19,_fqr2,_fqr78,_fqr13,_fqr5,_fqr88,_fqr276,_fqr201,_fqr411,_fqr482,_fqr412,_fqr325,_fqr417,_fqr326,_fqr526],[8,583663280,475646720,5325497160,14660404120,11765904,800,207182880,13784885912,921824392,(-2662760580),1284324171,143509528,201595360,8459364752,297867640,2662760580,8725253148]⟩,⟨[_fqr489,_fqr1,_fqr31,_fqr20,_fqr104,_fqr78,_fqr13,_fqr5,_fqr121,_fqr276,_fqr201,_fqr215,_fqr421,_fqr14,_fqr281,_fqr398,_fqr218,_fqr423],[12,875494920,36164127591,91021991962,9824538743,17648856,1200,199073955,2290426030,16507380744,(-11556462948),27352223700,(-2462487324),713470080,215264292,302393040,111700365,44710875156]⟩,⟨[_fqr489,_fqr1,_fqr19,_fqr2,_fqr78,_fqr13,_fqr201,_fqr376,_fqr421,_fqr14,_fqr281,_fqr398,_fqr218,_fqr60,_fqr65,_fqr444,_fqr430,_fqr445],[8,583663280,7988257740,40222905688,11765904,800,2662760580,9729217928,2615704461,475646720,143509528,201595360,532552116,13784885912,3664681648,1832340824,325369236,35352858948]⟩,⟨[_fqr489,_fqr1,_fqr20,_fqr78,_fqr13,_fqr122,_fqr201,_fqr262,_fqr376,_fqr421,_fqr14,_fqr281,_fqr398,_fqr218,_fqr446,_fqr65,_fqr444,_fqr447],[8,583663280,47160647428,11765904,800,60945533340,1035914400,17110143140,74916098128,(-19992109099),475646720,143509528,201595360,207182880,20363835500,4315420120,530863880,68093164732]⟩,⟨[_fqr489,_fqr1,_fqr19,_fqr2,_fqr78,_fqr13,_fqr201,_fqr376,_fqr421,_fqr14,_fqr281,_fqr398,_fqr218,_fqr446,_fqr60,_fqr65,_fqr444,_fqr445],[4,291831640,4807551960,12302591180,5882952,400,517957200,3237762784,697784913,237823360,71754764,100797680,103591440,1626846180,6892442956,2157710060,265431940,8728775484]⟩,⟨[_fqr489,_fqr1,_fqr20,_fqr78,_fqr13,_fqr5,_fqr122,_fqr201,_fqr262,_fqr376,_fqr421,_fqr14,_fqr281,_fqr398,_fqr218,_fqr446,_fqr65,_fqr447],[32,2334653120,157056188852,47063616,3200,530863880,212195732500,1489338200,57026999140,248701460032,(-67692209171),1902586880,574038112,806381440,297867640,75350407380,18323408240,244502305228]⟩]
private theorem _fqk20:FQ.allOk 17 _fqc20=true:=by decide +kernel
@[reducible] private noncomputable def _fqc21:List FQ.C:=[⟨[_fqr489,_fqr1,_fqr19,_fqr2,_fqr78,_fqr13,_fqr201,_fqr376,_fqr421,_fqr14,_fqr281,_fqr398,_fqr218,_fqr446,_fqr60,_fqr65,_fqr445,_fqr448],[4,291831640,4807551960,12302591180,5882952,400,517957200,3237762784,697784913,237823360,71754764,100797680,103591440,1626846180,6892442956,2157710060,8728775484,265431940]⟩,⟨[_fqr489,_fqr1,_fqr19,_fqr2,_fqr78,_fqr13,_fqr105,_fqr201,_fqr376,_fqr421,_fqr14,_fqr281,_fqr398,_fqr446,_fqr60,_fqr65,_fqr445,_fqr453],[4,291831640,5221917720,4118867420,5882952,400,103591440,103591440,2409031264,387010593,237823360,71754764,100797680,2455577700,6892442956,2364892940,4170752124,148933820]⟩,⟨[_fqr489,_fqr1,_fqr78,_fqr13,_fqr5,_fqr416,_fqr122,_fqr214,_fqr201,_fqr376,_fqr421,_fqr14,_fqr281,_fqr398,_fqr218,_fqr60,_fqr326,_fqr414],[32,2334653120,47063616,3200,530863880,18323408240,305504009,24414922403,42122028672,4199154804,(-6566632864),1902586880,574038112,806381440,297867640,54834039639,32612076737,46900745234]⟩,⟨[_fqr489,_fqr1,_fqr19,_fqr2,_fqr78,_fqr13,_fqr105,_fqr416,_fqr201,_fqr262,_fqr376,_fqr421,_fqr14,_fqr281,_fqr398,_fqr218,_fqr60,_fqr415],[20,1459158200,42791991932,6256431105,29414760,2000,331789925,11452130150,1262626300,5809024144,36770591096,(-4767725390),1189116800,358773820,503988400,186167275,34462214780,16597574444]⟩,⟨[_fqr489,_fqr1,_fqr31,_fqr20,_fqr104,_fqr78,_fqr13,_fqr22,_fqr215,_fqr376,_fqr421,_fqr14,_fqr281,_fqr398,_fqr27,_fqr234,_fqr231,_fqr423],[2,145915820,872990626,6682368586,284831968,2941476,200,665690145,2525684174,1100924192,(-483225879),118911680,35877382,50398840,591223235,25853368,25897860,2256071652]⟩,⟨[_fqr489,_fqr1,_fqr78,_fqr13,_fqr22,_fqr122,_fqr201,_fqr376,_fqr421,_fqr14,_fqr281,_fqr398,_fqr27,_fqr230,_fqr231,_fqr446,_fqr60,_fqr527],[62,4523390420,91185756,6200,20636394495,19266835880,102590353826,239309357604,(-38590943699),3686262080,1112198842,1562364040,18327920285,70951075776,3163927805,48945308666,87566029938,4722188290]⟩,⟨[_fqr489,_fqr1,_fqr19,_fqr2,_fqr78,_fqr13,_fqr22,_fqr201,_fqr376,_fqr421,_fqr14,_fqr281,_fqr398,_fqr27,_fqr230,_fqr446,_fqr60,_fqr528],[2,145915820,2662754580,3665101030,2941476,200,665690145,757811571,2616547334,(-224247279),118911680,35877382,50398840,591223235,757811571,2089191861,3446221478,51795720]⟩,⟨[_fqr489,_fqr1,_fqr2,_fqr78,_fqr13,_fqr6,_fqr122,_fqr201,_fqr376,_fqr421,_fqr14,_fqr281,_fqr398,_fqr231,_fqr446,_fqr63,_fqr240,_fqr65],[2,145915820,9307306174,2941476,200,74466910,6729915264,2551537542,6203999276,(-483225879),118911680,35877382,50398840,25897860,5398540974,(-3283693786),2292558942,1331380290]⟩,⟨[_fqr489,_fqr1,_fqr2,_fqr104,_fqr78,_fqr13,_fqr22,_fqr214,_fqr201,_fqr376,_fqr421,_fqr14,_fqr281,_fqr398,_fqr27,_fqr267,_fqr249,_fqr60],[2,145915820,1106562569,147732945,2941476,200,665690145,1158735429,3069494742,2604971960,(-483225879),118911680,35877382,50398840,591223235,484731773,25897860,4448910451]⟩,⟨[_fqr489,_fqr1,_fqr19,_fqr2,_fqr78,_fqr13,_fqr22,_fqr122,_fqr214,_fqr201,_fqr376,_fqr421,_fqr14,_fqr281,_fqr398,_fqr27,_fqr259,_fqr260],[2,145915820,2767482676,32378466,2941476,200,665690145,3446221478,1997077974,5436789432,3986191160,(-742204479),118911680,35877382,50398840,591223235,813423090,51795720]⟩,⟨[_fqr489,_fqr1,_fqr315,_fqr19,_fqr2,_fqr78,_fqr13,_fqr105,_fqr121,_fqr122,_fqr214,_fqr201,_fqr215,_fqr376,_fqr355,_fqr304,_fqr277,_fqr218],[12,875494920,713470080,3869771276,12281222991,17648856,1200,199073955,2290426030,10817790358,5941740114,16292370092,1892278120,15423324880,2860635234,215264292,302393040,111700365]⟩,⟨[_fqr489,_fqr1,_fqr315,_fqr19,_fqr2,_fqr20,_fqr78,_fqr13,_fqr22,_fqr201,_fqr215,_fqr376,_fqr355,_fqr304,_fqr277,_fqr27,_fqr230,_fqr231],[2,145915820,118911680,838329006,1270922536,1779652018,2941476,200,665690145,752023884,1306468374,2604971960,483225879,35877382,50398840,591223235,493045284,25897860]⟩,⟨[_fqr489,_fqr1,_fqr315,_fqr2,_fqr78,_fqr13,_fqr22,_fqr122,_fqr214,_fqr215,_fqr262,_fqr376,_fqr355,_fqr304,_fqr277,_fqr27,_fqr267,_fqr249],[2,145915820,118911680,1497919386,2941476,200,665690145,1026337506,86326200,757804032,462338142,2604971960,483225879,35877382,50398840,591223235,93374956,25897860]⟩,⟨[_fqr489,_fqr1,_fqr315,_fqr19,_fqr2,_fqr78,_fqr13,_fqr22,_fqr122,_fqr214,_fqr201,_fqr376,_fqr355,_fqr304,_fqr277,_fqr27,_fqr259,_fqr260],[2,145915820,118911680,2767482676,32378466,2941476,200,665690145,3446221478,1997077974,5436789432,3986191160,742204479,35877382,50398840,591223235,813423090,51795720]⟩,⟨[_fqr489,_fqr1,_fqr315,_fqr19,_fqr2,_fqr78,_fqr13,_fqr105,_fqr121,_fqr122,_fqr214,_fqr201,_fqr215,_fqr376,_fqr306,_fqr477,_fqr218,_fqr277],[12,875494920,713470080,3869771276,12281222991,17648856,1200,199073955,2290426030,10817790358,5941740114,16292370092,1892278120,15423324880,215264292,2860635234,111700365,302393040]⟩,⟨[_fqr489,_fqr1,_fqr315,_fqr19,_fqr2,_fqr20,_fqr78,_fqr13,_fqr22,_fqr201,_fqr215,_fqr376,_fqr306,_fqr477,_fqr27,_fqr230,_fqr231,_fqr277],[2,145915820,118911680,838329006,1270922536,1779652018,2941476,200,665690145,752023884,1306468374,2604971960,35877382,483225879,591223235,493045284,25897860,50398840]⟩,⟨[_fqr489,_fqr1,_fqr315,_fqr2,_fqr78,_fqr13,_fqr22,_fqr122,_fqr214,_fqr215,_fqr262,_fqr376,_fqr306,_fqr477,_fqr27,_fqr267,_fqr249,_fqr277],[2,145915820,118911680,1497919386,2941476,200,665690145,1026337506,86326200,757804032,462338142,2604971960,35877382,483225879,591223235,93374956,25897860,50398840]⟩,⟨[_fqr489,_fqr1,_fqr315,_fqr19,_fqr2,_fqr78,_fqr13,_fqr22,_fqr122,_fqr214,_fqr201,_fqr376,_fqr306,_fqr477,_fqr27,_fqr259,_fqr260,_fqr277],[2,145915820,118911680,2767482676,32378466,2941476,200,665690145,3446221478,1997077974,5436789432,3986191160,35877382,742204479,591223235,813423090,51795720,50398840]⟩,⟨[_fqr489,_fqr315,_fqr19,_fqr2,_fqr20,_fqr78,_fqr132,_fqr13,_fqr5,_fqr6,_fqr121,_fqr199,_fqr201,_fqr479,_fqr127,_fqr484,_fqr524,_fqr529],[5,297279200,4973834156,973414283,1219183028,3834065408,535914856,500,129489300,186167275,1109483575,1645398431,(-2754882006),(-3122243082),(-364789550),89693455,125997100,530038446]⟩,⟨[_fqr489,_fqr19,_fqr2,_fqr20,_fqr78,_fqr132,_fqr13,_fqr5,_fqr6,_fqr121,_fqr199,_fqr201,_fqr479,_fqr127,_fqr484,_fqr524,_fqr530,_fqr14],[5,4973834156,973414283,1219183028,3834065408,535914856,500,129489300,186167275,1109483575,1645398431,(-2754882006),(-3122243082),(-364789550),89693455,125997100,530038446,297279200]⟩,⟨[_fqr489,_fqr315,_fqr19,_fqr2,_fqr78,_fqr13,_fqr5,_fqr121,_fqr122,_fqr214,_fqr201,_fqr215,_fqr479,_fqr127,_fqr484,_fqr524,_fqr531,_fqr218],[12,713470080,4400635156,19049737461,17648856,1200,199073955,2290426030,9225198718,5079086309,13505334722,2290426030,12424374440,(-875494920),215264292,302393040,2462487324,111700365]⟩,⟨[_fqr489,_fqr315,_fqr19,_fqr2,_fqr78,_fqr13,_fqr22,_fqr214,_fqr201,_fqr215,_fqr479,_fqr127,_fqr484,_fqr524,_fqr531,_fqr27,_fqr230,_fqr231],[4,237823360,3456310030,762193054,5882952,400,1331380290,889826009,3283699786,1723110739,4918112280,(-291831640),71754764,100797680,966451758,1182446470,96264559,51795720]⟩,⟨[_fqr489,_fqr315,_fqr2,_fqr78,_fqr13,_fqr5,_fqr22,_fqr214,_fqr201,_fqr215,_fqr479,_fqr127,_fqr484,_fqr524,_fqr531,_fqr27,_fqr267,_fqr249],[1610,95723902400,2005170602004,2367888180,161000,28960223184,535880566725,282919574580,785082066660,817054505130,1207267574460,(-117462235100),28881292510,40571066200,244195716675,475934704175,366656416570,6367665708]⟩,⟨[_fqr489,_fqr315,_fqr19,_fqr2,_fqr78,_fqr13,_fqr22,_fqr122,_fqr214,_fqr201,_fqr479,_fqr127,_fqr484,_fqr524,_fqr531,_fqr27,_fqr259,_fqr260],[2,118911680,2767482676,32378466,2941476,200,665690145,3446221478,1997077974,5436789432,3840275340,(-145915820),35877382,50398840,742204479,591223235,813423090,51795720]⟩,⟨[_fqr489,_fqr315,_fqr19,_fqr2,_fqr20,_fqr78,_fqr132,_fqr13,_fqr5,_fqr6,_fqr121,_fqr199,_fqr201,_fqr346,_fqr129,_fqr484,_fqr524,_fqr532],[15,891837600,14921502468,2920242849,3657549084,11502196224,1607744568,1500,388467900,558501825,3328450725,4936195293,(-8264646018),(-9001939696),364789550,269080365,377991300,1590115338]⟩,⟨[_fqr489,_fqr19,_fqr2,_fqr78,_fqr132,_fqr13,_fqr5,_fqr6,_fqr7,_fqr121,_fqr214,_fqr215,_fqr346,_fqr129,_fqr484,_fqr524,_fqr533,_fqr14],[18,14230153996,12601944834,3812697780,3786224496,1800,466161480,670202190,8247645864,6743356158,2247785386,2281934790,41681264,437747460,322896438,453589560,(-125113263),1070205120]⟩,⟨[_fqr489,_fqr315,_fqr19,_fqr2,_fqr78,_fqr13,_fqr105,_fqr22,_fqr121,_fqr122,_fqr214,_fqr201,_fqr215,_fqr346,_fqr129,_fqr484,_fqr524,_fqr534],[6,356735040,2307220188,2622049998,8824428,600,155387160,223400730,1182446470,3882323524,2040033682,5093041736,1318473610,5036889680,145915820,107632146,151196520,983516157]⟩,⟨[_fqr489,_fqr315,_fqr19,_fqr2,_fqr20,_fqr104,_fqr78,_fqr132,_fqr13,_fqr5,_fqr6,_fqr121,_fqr335,_fqr201,_fqr215,_fqr348,_fqr484,_fqr524],[1,59455840,665687145,806449714,809210948,46392515,225718017,224247279,100,25897860,37233455,221896715,13883636,(-268289230),353358964,59074274,17938691,25199420]⟩]
private theorem _fqk21:FQ.allOk 17 _fqc21=true:=by decide +kernel
@[reducible] private noncomputable def _fqc22:List FQ.C:=[⟨[_fqr102,_fqr1,_fqr31,_fqr2,_fqr20,_fqr104,_fqr3,_fqr132,_fqr13,_fqr5,_fqr6,_fqr121,_fqr16,_fqr153,_fqr14,_fqr154,_fqr155,_fqr156,_fqr157],[20,889195340,635842440,4732468442,3026746724,6271275908,4564754230,3208286570,2000,575083000,1211699520,4941516920,11858072036,4392748326,984693280,571133160,2803198207,2803198207,248110340]⟩,⟨[_fqr102,_fqr1,_fqr31,_fqr2,_fqr20,_fqr104,_fqr3,_fqr132,_fqr13,_fqr5,_fqr6,_fqr121,_fqr16,_fqr153,_fqr163,_fqr164,_fqr155,_fqr165,_fqr166],[20,889195340,635842440,4732468442,3026746724,6271275908,4564754230,3208286570,2000,575083000,1211699520,4941516920,11858072036,4392748326,984693280,571133160,2803198207,2803198207,248110340]⟩,⟨[_fqr102,_fqr1,_fqr31,_fqr2,_fqr20,_fqr104,_fqr3,_fqr132,_fqr13,_fqr5,_fqr6,_fqr121,_fqr16,_fqr153,_fqr163,_fqr169,_fqr155,_fqr170,_fqr166],[20,889195340,635842440,4732468442,3026746724,6271275908,4564754230,3208286570,2000,575083000,1211699520,4941516920,11858072036,4392748326,984693280,571133160,2803198207,2803198207,248110340]⟩,⟨[_fqr102,_fqr1,_fqr31,_fqr2,_fqr20,_fqr104,_fqr3,_fqr132,_fqr13,_fqr5,_fqr6,_fqr121,_fqr16,_fqr153,_fqr170,_fqr163,_fqr169,_fqr155,_fqr166],[20,889195340,635842440,4732468442,3026746724,6271275908,4564754230,3208286570,2000,575083000,1211699520,4941516920,11858072036,4392748326,2803198207,984693280,571133160,2803198207,248110340]⟩,⟨[_fqr102,_fqr1,_fqr2,_fqr173,_fqr3,_fqr13,_fqr5,_fqr6,_fqr121,_fqr89,_fqr174,_fqr8,_fqr153,_fqr175,_fqr176,_fqr125,_fqr169,_fqr155,_fqr177],[6,266758602,2404195833,325569768,2331912240,600,172524900,363509856,1181631936,622692870,44511909,190752732,694204672,2868611155,295407984,806990214,171339948,295407984,74433102]⟩,⟨[_fqr102,_fqr31,_fqr2,_fqr21,_fqr3,_fqr132,_fqr13,_fqr5,_fqr22,_fqr88,_fqr106,_fqr153,_fqr185,_fqr140,_fqr186,_fqr187,_fqr159,_fqr171,_fqr184],[6,190752732,516384641,1339202674,1369426269,962485971,600,172524900,363509856,3720345516,266758602,196545215,295407984,929680644,74433102,171339948,2289178363,1844904175,514019844]⟩,⟨[_fqr102,_fqr2,_fqr3,_fqr132,_fqr13,_fqr5,_fqr6,_fqr22,_fqr174,_fqr8,_fqr106,_fqr153,_fqr175,_fqr140,_fqr186,_fqr187,_fqr190,_fqr191,_fqr184],[6,1706956062,1369426269,962485971,600,172524900,93033507,270476349,1857829899,190752732,266758602,196545215,2529774095,929680644,74433102,171339948,295407984,148866204,514019844]⟩,⟨[_fqr275,_fqr1,_fqr278,_fqr31,_fqr2,_fqr3,_fqr4,_fqr5,_fqr6,_fqr321,_fqr313,_fqr314,_fqr315,_fqr282,_fqr60,_fqr65,_fqr285,_fqr322,_fqr323],[2,397490180,106485676,2844922690,3665410804,7581144,231470052,51758470,73250794,1529938082,13139344,(-727307181),90641296,38578308,3443731790,1315016608,1529938082,1529938082,4374892772]⟩,⟨[_fqr333,_fqr315,_fqr334,_fqr19,_fqr2,_fqr20,_fqr339,_fqr78,_fqr132,_fqr13,_fqr5,_fqr6,_fqr340,_fqr335,_fqr276,_fqr135,_fqr336,_fqr341,_fqr337],[60,3194570280,2719238880,14082562740,31441688544,14835638908,19699761356,26021922312,26249356632,6944101560,1552754100,2197523820,13150166080,11924705400,35781060612,2779998501,394180320,32849927436,1157349240]⟩,⟨[_fqr333,_fqr315,_fqr334,_fqr19,_fqr2,_fqr20,_fqr78,_fqr132,_fqr13,_fqr5,_fqr6,_fqr7,_fqr340,_fqr335,_fqr276,_fqr135,_fqr336,_fqr341,_fqr338],[20,1064856760,906412960,4694187580,10480562848,11511800088,8673974104,8749785544,2314700520,517584700,732507940,19699761356,10949975812,3974901800,11927020204,926666167,131393440,10949975812,385783080]⟩,⟨[_fqr333,_fqr315,_fqr19,_fqr2,_fqr20,_fqr78,_fqr132,_fqr13,_fqr5,_fqr6,_fqr7,_fqr340,_fqr335,_fqr276,_fqr280,_fqr342,_fqr15,_fqr338,_fqr341],[20,1064856760,4694187580,10480562848,11511800088,8673974104,8749785544,2314700520,517584700,732507940,19699761356,10949975812,3974901800,11927020204,1320846487,131393440,906412960,385783080,10949975812]⟩,⟨[_fqr333,_fqr315,_fqr334,_fqr19,_fqr2,_fqr20,_fqr339,_fqr78,_fqr132,_fqr13,_fqr5,_fqr6,_fqr340,_fqr280,_fqr342,_fqr345,_fqr341,_fqr127,_fqr338],[60,3194570280,2719238880,14082562740,31441688544,14835638908,19699761356,26021922312,26249356632,6944101560,1552754100,2197523820,13150166080,3962539461,394180320,35781060612,32849927436,(-11924705400),1157349240]⟩,⟨[_fqr333,_fqr315,_fqr334,_fqr19,_fqr2,_fqr20,_fqr339,_fqr78,_fqr132,_fqr13,_fqr5,_fqr6,_fqr340,_fqr280,_fqr342,_fqr341,_fqr346,_fqr129,_fqr338],[60,3194570280,2719238880,14082562740,31441688544,14835638908,19699761356,26021922312,26249356632,6944101560,1552754100,2197523820,13150166080,3962539461,394180320,32849927436,(-31806158812),3974901800,1157349240]⟩,⟨[_fqr333,_fqr315,_fqr334,_fqr19,_fqr2,_fqr20,_fqr339,_fqr78,_fqr132,_fqr13,_fqr5,_fqr6,_fqr340,_fqr280,_fqr342,_fqr341,_fqr347,_fqr348,_fqr338],[60,3194570280,2719238880,14082562740,31441688544,14835638908,19699761356,26021922312,26249356632,6944101560,1552754100,2197523820,13150166080,3962539461,394180320,32849927436,23856355212,11924705400,1157349240]⟩,⟨[_fqr333,_fqr334,_fqr19,_fqr2,_fqr339,_fqr78,_fqr13,_fqr5,_fqr6,_fqr7,_fqr340,_fqr335,_fqr276,_fqr351,_fqr349,_fqr350,_fqr14,_fqr338,_fqr341],[28,1268978144,15321648156,16422745096,366906144,8643649528,3240580728,724618580,1025511116,21229076140,13213102884,5564862520,13197914068,8749785544,452624475,183950816,1490799464,540096312,13580009028]⟩,⟨[_fqr333,_fqr315,_fqr334,_fqr2,_fqr21,_fqr3,_fqr13,_fqr6,_fqr352,_fqr88,_fqr340,_fqr335,_fqr122,_fqr143,_fqr353,_fqr149,_fqr350,_fqr305,_fqr338],[4,212971352,181282592,8586260712,3200730616,15162288,462940104,146501588,103516940,2319482396,103516940,794980360,1263733628,1994586284,221379172,4302079444,26278688,896679201,77156616]⟩,⟨[_fqr333,_fqr315,_fqr334,_fqr2,_fqr21,_fqr3,_fqr13,_fqr6,_fqr352,_fqr88,_fqr340,_fqr335,_fqr122,_fqr143,_fqr353,_fqr149,_fqr354,_fqr282,_fqr338],[4,212971352,181282592,8586260712,3200730616,15162288,462940104,146501588,103516940,2319482396,103516940,794980360,1263733628,1994586284,221379172,4302079444,817843137,26278688,77156616]⟩,⟨[_fqr333,_fqr315,_fqr334,_fqr2,_fqr21,_fqr3,_fqr13,_fqr6,_fqr352,_fqr88,_fqr340,_fqr335,_fqr122,_fqr143,_fqr353,_fqr149,_fqr355,_fqr342,_fqr338],[4,212971352,181282592,8586260712,3200730616,15162288,462940104,146501588,103516940,2319482396,103516940,794980360,1263733628,1994586284,221379172,4302079444,817843137,26278688,77156616]⟩,⟨[_fqr333,_fqr1,_fqr19,_fqr2,_fqr3,_fqr13,_fqr5,_fqr22,_fqr88,_fqr276,_fqr122,_fqr356,_fqr153,_fqr14,_fqr357,_fqr362,_fqr358,_fqr184,_fqr361],[6,1192470540,702358292,1637328242,22743432,694410156,155275410,219752382,3505545060,6765625846,705897982,(-3664855542),1529938082,319457028,271923888,2737493953,39418032,2737493953,115734924]⟩,⟨[_fqr333,_fqr1,_fqr19,_fqr2,_fqr3,_fqr13,_fqr5,_fqr22,_fqr88,_fqr276,_fqr122,_fqr356,_fqr153,_fqr14,_fqr357,_fqr358,_fqr184,_fqr362,_fqr361],[6,1192470540,702358292,1637328242,22743432,694410156,155275410,219752382,3505545060,6765625846,705897982,(-3664855542),1529938082,319457028,271923888,39418032,2737493953,2737493953,115734924]⟩,⟨[_fqr333,_fqr1,_fqr19,_fqr2,_fqr3,_fqr13,_fqr5,_fqr22,_fqr88,_fqr276,_fqr122,_fqr356,_fqr153,_fqr367,_fqr363,_fqr15,_fqr364,_fqr184,_fqr366],[6,1192470540,702358292,1637328242,22743432,694410156,155275410,219752382,3505545060,6765625846,705897982,(-3664855542),1529938082,2737493953,319457028,271923888,39418032,2737493953,115734924]⟩,⟨[_fqr333,_fqr1,_fqr19,_fqr2,_fqr3,_fqr13,_fqr5,_fqr22,_fqr88,_fqr276,_fqr122,_fqr356,_fqr153,_fqr363,_fqr15,_fqr364,_fqr184,_fqr367,_fqr366],[6,1192470540,702358292,1637328242,22743432,694410156,155275410,219752382,3505545060,6765625846,705897982,(-3664855542),1529938082,319457028,271923888,39418032,2737493953,2737493953,115734924]⟩,⟨[_fqr333,_fqr1,_fqr19,_fqr2,_fqr3,_fqr13,_fqr5,_fqr22,_fqr88,_fqr276,_fqr122,_fqr356,_fqr153,_fqr363,_fqr368,_fqr369,_fqr184,_fqr372,_fqr371],[6,1192470540,702358292,1637328242,22743432,694410156,155275410,219752382,3505545060,6765625846,705897982,(-3664855542),1529938082,319457028,271923888,39418032,2737493953,2737493953,115734924]⟩,⟨[_fqr333,_fqr1,_fqr334,_fqr20,_fqr339,_fqr78,_fqr132,_fqr13,_fqr5,_fqr6,_fqr340,_fqr276,_fqr122,_fqr200,_fqr394,_fqr303,_fqr14,_fqr395,_fqr338],[12,2384941080,543847776,17923440672,5457427314,8239334548,8284821412,1388820312,310550820,439504764,2630033216,7806221128,2816512548,7587375214,(-8087460530),2309982935,638914056,78836064,231469848]⟩,⟨[_fqr333,_fqr1,_fqr315,_fqr334,_fqr19,_fqr2,_fqr20,_fqr339,_fqr78,_fqr132,_fqr13,_fqr5,_fqr6,_fqr340,_fqr276,_fqr394,_fqr396,_fqr277,_fqr366],[60,11924705400,3194570280,2719238880,14082562740,31441688544,14835638908,19699761356,26021922312,26249356632,6944101560,1552754100,2197523820,13150166080,23856355212,(-32849927436),3962539461,394180320,1157349240]⟩,⟨[_fqr333,_fqr1,_fqr19,_fqr2,_fqr20,_fqr339,_fqr78,_fqr132,_fqr13,_fqr5,_fqr6,_fqr340,_fqr276,_fqr394,_fqr397,_fqr14,_fqr357,_fqr398,_fqr371],[60,11924705400,14082562740,31441688544,14835638908,19699761356,26021922312,26249356632,6944101560,1552754100,2197523820,13150166080,23856355212,(-32849927436),3962539461,3194570280,2719238880,394180320,1157349240]⟩,⟨[_fqr333,_fqr1,_fqr315,_fqr2,_fqr78,_fqr13,_fqr5,_fqr6,_fqr276,_fqr410,_fqr394,_fqr411,_fqr15,_fqr412,_fqr361,_fqr413,_fqr60,_fqr65,_fqr414],[2,397490180,106485676,613115784,1522356938,231470052,51758470,73250794,135154760,764969041,(-764969041),77079892,90641296,13139344,38578308,1784435366,383855626,1315016608,1234387799]⟩,⟨[_fqr333,_fqr1,_fqr315,_fqr19,_fqr2,_fqr20,_fqr78,_fqr132,_fqr13,_fqr5,_fqr416,_fqr276,_fqr394,_fqr411,_fqr15,_fqr412,_fqr361,_fqr417,_fqr418],[20,3974901800,1064856760,4694187580,10480562848,561824276,8673974104,8749785544,2314700520,517584700,13150166080,7952118404,(-10949975812),1320846487,906412960,131393440,385783080,732507940,10949975812]⟩,⟨[_fqr333,_fqr1,_fqr315,_fqr2,_fqr78,_fqr132,_fqr13,_fqr5,_fqr6,_fqr276,_fqr122,_fqr394,_fqr411,_fqr15,_fqr412,_fqr361,_fqr63,_fqr419,_fqr65],[20,3974901800,1064856760,15174750428,8673974104,8749785544,2314700520,517584700,732507940,7952118404,4694187580,(-10949975812),1320846487,906412960,131393440,385783080,(-5256011856),(-10949975812),13150166080]⟩,⟨[_fqr333,_fqr1,_fqr334,_fqr31,_fqr339,_fqr3,_fqr13,_fqr5,_fqr340,_fqr420,_fqr394,_fqr376,_fqr421,_fqr14,_fqr282,_fqr338,_fqr60,_fqr422,_fqr423],[12,2384941080,543847776,4841334085,9779923749,45486864,1388820312,200674629,2263779246,9088840664,15772199952,3557737180,(-2931189681),638914056,78836064,231469848,18398611494,109876191,17296068252]⟩,⟨[_fqr333,_fqr1,_fqr334,_fqr19,_fqr2,_fqr3,_fqr13,_fqr394,_fqr376,_fqr421,_fqr14,_fqr282,_fqr338,_fqr60,_fqr422,_fqr65,_fqr444,_fqr430,_fqr445],[5,993725450,226603240,2817317655,24943726306,18952860,578675130,1643770760,6774499825,1425527800,266214190,32848360,96445770,8609329475,328754152,2263779246,1131889623,199357977,21906323565]⟩,⟨[_fqr333,_fqr1,_fqr334,_fqr20,_fqr3,_fqr13,_fqr122,_fqr394,_fqr262,_fqr376,_fqr421,_fqr14,_fqr282,_fqr338,_fqr422,_fqr446,_fqr65,_fqr444,_fqr447],[2,397490180,90641296,9595101796,7581144,231470052,13038833586,258792350,3837730190,17263288782,(-4525988583),106485676,13139344,38578308,51758470,4635162098,1064998080,133783086,14811997018]⟩]
private theorem _fqk22:FQ.allOk 18 _fqc22=true:=by decide +kernel
@[reducible] private noncomputable def _fqc23:List FQ.C:=[⟨[_fqr333,_fqr1,_fqr334,_fqr19,_fqr2,_fqr3,_fqr13,_fqr394,_fqr376,_fqr421,_fqr14,_fqr282,_fqr338,_fqr60,_fqr422,_fqr446,_fqr65,_fqr444,_fqr445],[4,794980360,181282592,3051286032,12299634728,15162288,462940104,517584700,3824736044,542348309,212971352,26278688,77156616,6887463580,103516940,1594863816,2129996160,267566172,8753307864]⟩,⟨[_fqr333,_fqr1,_fqr334,_fqr20,_fqr3,_fqr13,_fqr5,_fqr122,_fqr394,_fqr262,_fqr376,_fqr421,_fqr14,_fqr282,_fqr338,_fqr422,_fqr446,_fqr65,_fqr447],[32,6359842880,1450260736,121681254268,121298304,3703520832,535132344,176780962908,1465015880,49898337644,224839915488,(-60040881873),1703770816,210229504,617252928,293003176,68008571612,18110233968,208897504228]⟩,⟨[_fqr333,_fqr1,_fqr334,_fqr19,_fqr2,_fqr3,_fqr13,_fqr394,_fqr376,_fqr421,_fqr14,_fqr282,_fqr338,_fqr60,_fqr422,_fqr446,_fqr65,_fqr445,_fqr448],[4,794980360,181282592,3051286032,12299634728,15162288,462940104,517584700,3824736044,542348309,212971352,26278688,77156616,6887463580,103516940,1594863816,2129996160,8753307864,267566172]⟩,⟨[_fqr333,_fqr1,_fqr334,_fqr19,_fqr2,_fqr3,_fqr13,_fqr352,_fqr394,_fqr376,_fqr421,_fqr14,_fqr282,_fqr338,_fqr60,_fqr446,_fqr65,_fqr445,_fqr453],[4,794980360,181282592,3465353792,4121796468,15162288,462940104,103516940,103516940,2996600524,231797489,212971352,26278688,77156616,6887463580,2422999336,2337030040,4198562504,146501588]⟩,⟨[_fqr333,_fqr1,_fqr334,_fqr3,_fqr13,_fqr5,_fqr352,_fqr416,_fqr420,_fqr394,_fqr376,_fqr421,_fqr14,_fqr282,_fqr338,_fqr60,_fqr422,_fqr418,_fqr414],[872,173305718480,39519605056,3305378784,100920942672,9741022289,4841334085,493503875628,610428636039,1204209205532,574829395300,(-222682451656),46427754736,5728753984,16820142288,1501467060440,7984336546,671839719400,859858231342]⟩,⟨[_fqr333,_fqr1,_fqr334,_fqr19,_fqr2,_fqr3,_fqr13,_fqr352,_fqr416,_fqr394,_fqr262,_fqr376,_fqr421,_fqr14,_fqr282,_fqr338,_fqr60,_fqr422,_fqr415],[20,3974901800,906412960,34024500936,6025614295,75811440,2314700520,334457715,11318896230,1250092640,5810079972,39688338388,(-5554231565),1064856760,131393440,385783080,34437317900,183126985,16460060772]⟩,⟨[_fqr333,_fqr1,_fqr334,_fqr31,_fqr339,_fqr3,_fqr13,_fqr22,_fqr276,_fqr420,_fqr394,_fqr421,_fqr14,_fqr282,_fqr338,_fqr60,_fqr27,_fqr423,_fqr458],[12,2384941080,543847776,7588238860,12812836332,45486864,1388820312,3945049824,2595329516,7330821608,9179628492,(-1832427771),638914056,78836064,231469848,20662390740,3505545060,17735573016,310550820]⟩,⟨[_fqr333,_fqr1,_fqr334,_fqr19,_fqr2,_fqr3,_fqr13,_fqr22,_fqr394,_fqr376,_fqr421,_fqr14,_fqr282,_fqr338,_fqr60,_fqr27,_fqr459,_fqr460,_fqr446],[4,794980360,181282592,2533701332,5156965868,15162288,462940104,1315016608,2823899832,8437366308,(-1128393957),212971352,26278688,77156616,6887463580,1168515020,2306315132,51758470,3901178948]⟩,⟨[_fqr333,_fqr1,_fqr334,_fqr2,_fqr3,_fqr13,_fqr22,_fqr394,_fqr376,_fqr421,_fqr14,_fqr282,_fqr338,_fqr60,_fqr27,_fqr267,_fqr470,_fqr471,_fqr472],[36,7154823240,1631543328,30405469220,136460592,4166460936,11835149472,13711561644,52529223084,(-10155545613),1916742168,236508192,694409544,53983560424,10516635180,24456761236,23407073688,32460373032,465826230]⟩,⟨[_fqr333,_fqr1,_fqr334,_fqr2,_fqr3,_fqr13,_fqr22,_fqr420,_fqr394,_fqr376,_fqr421,_fqr14,_fqr282,_fqr338,_fqr60,_fqr27,_fqr267,_fqr446,_fqr473],[36,7154823240,1631543328,14834117356,136460592,4166460936,11835149472,20048907192,55488459276,55887389580,(-10155545613),1916742168,236508192,694409544,76271245280,10516635180,4967548460,5037249744,465826230]⟩,⟨[_fqr333,_fqr1,_fqr334,_fqr19,_fqr3,_fqr13,_fqr22,_fqr122,_fqr420,_fqr394,_fqr376,_fqr421,_fqr14,_fqr282,_fqr338,_fqr60,_fqr27,_fqr474,_fqr475],[4,794980360,181282592,3869321136,15162288,462940104,1315016608,6786069628,3981011832,10865756380,8597032076,(-1645978657),212971352,26278688,77156616,101393952,1168515020,1594863816,103516940]⟩,⟨[_fqr333,_fqr1,_fqr334,_fqr2,_fqr3,_fqr13,_fqr6,_fqr122,_fqr394,_fqr215,_fqr376,_fqr421,_fqr14,_fqr282,_fqr338,_fqr63,_fqr419,_fqr65,_fqr460],[12,2384941080,543847776,7467285808,45486864,1388820312,439504764,2816512548,4570520548,10820124344,17509741028,(-3385181871),638914056,78836064,231469848,(-25434619184),3017766448,7890099648,155275410]⟩,⟨[_fqr333,_fqr1,_fqr315,_fqr334,_fqr2,_fqr3,_fqr13,_fqr352,_fqr22,_fqr88,_fqr340,_fqr122,_fqr420,_fqr394,_fqr215,_fqr376,_fqr355,_fqr476,_fqr338],[108,21464469720,5750226504,4894629984,42050955852,409381776,12499382808,2794957380,3955542876,2117857236,20327317948,64450956772,36307386460,91389798812,24766346176,112868351172,22081764699,709524576,2083228632]⟩,⟨[_fqr333,_fqr1,_fqr315,_fqr334,_fqr2,_fqr3,_fqr13,_fqr352,_fqr88,_fqr340,_fqr122,_fqr420,_fqr394,_fqr215,_fqr376,_fqr342,_fqr477,_fqr422,_fqr338],[12,2384941080,638914056,543847776,10862020521,45486864,1388820312,200674629,479486784,2103950318,9350602262,5784034130,15998207656,2182087844,17228978724,78836064,3332538939,109876191,231469848]⟩,⟨[_fqr333,_fqr1,_fqr315,_fqr334,_fqr2,_fqr20,_fqr3,_fqr13,_fqr22,_fqr420,_fqr394,_fqr215,_fqr376,_fqr342,_fqr477,_fqr27,_fqr459,_fqr460,_fqr338],[12,2384941080,638914056,543847776,7467285808,10144533044,45486864,1388820312,3945049824,100626950,4771774448,7701730946,17509741028,78836064,3385181871,3505545060,2917139498,155275410,231469848]⟩,⟨[_fqr333,_fqr1,_fqr315,_fqr334,_fqr2,_fqr339,_fqr3,_fqr13,_fqr22,_fqr420,_fqr394,_fqr376,_fqr342,_fqr477,_fqr27,_fqr267,_fqr478,_fqr60,_fqr338],[36,7154823240,1916742168,1631543328,9517020404,2518624872,136460592,4166460936,11835149472,20888448816,55488459276,52529223084,236508192,10155545613,10516635180,3568312420,465826230,74872009240,694409544]⟩,⟨[_fqr333,_fqr1,_fqr315,_fqr334,_fqr19,_fqr2,_fqr3,_fqr13,_fqr22,_fqr122,_fqr420,_fqr394,_fqr376,_fqr342,_fqr477,_fqr27,_fqr474,_fqr475,_fqr338],[4,794980360,212971352,181282592,3767927184,101393952,15162288,462940104,1315016608,6887463580,3981011832,10865756380,8597032076,26278688,1645978657,1168515020,1594863816,103516940,77156616]⟩,⟨[_fqr333,_fqr315,_fqr334,_fqr19,_fqr2,_fqr20,_fqr339,_fqr78,_fqr132,_fqr13,_fqr5,_fqr6,_fqr340,_fqr394,_fqr215,_fqr479,_fqr127,_fqr398,_fqr480],[6,319457028,271923888,1408256274,4200846044,3596918270,913298946,1809684339,1832427771,694410156,155275410,219752382,1315016608,(-2228315554),1320846487,(-1464751682),(-1192470540),39418032,115734924]⟩,⟨[_fqr333,_fqr315,_fqr334,_fqr19,_fqr2,_fqr20,_fqr339,_fqr78,_fqr132,_fqr13,_fqr5,_fqr6,_fqr340,_fqr394,_fqr215,_fqr346,_fqr129,_fqr398,_fqr480],[6,319457028,271923888,1408256274,4200846044,3596918270,913298946,1809684339,1832427771,694410156,155275410,219752382,1315016608,(-2228315554),1320846487,(-1067261502),397490180,39418032,115734924]⟩,⟨[_fqr333,_fqr315,_fqr334,_fqr19,_fqr2,_fqr20,_fqr339,_fqr78,_fqr132,_fqr13,_fqr5,_fqr6,_fqr340,_fqr394,_fqr215,_fqr347,_fqr348,_fqr398,_fqr480],[6,319457028,271923888,1408256274,4200846044,3596918270,913298946,1809684339,1832427771,694410156,155275410,219752382,1315016608,(-2228315554),1320846487,272281142,1192470540,39418032,115734924]⟩,⟨[_fqr489,_fqr1,_fqr19,_fqr2,_fqr20,_fqr104,_fqr78,_fqr132,_fqr13,_fqr5,_fqr6,_fqr121,_fqr276,_fqr153,_fqr14,_fqr493,_fqr155,_fqr362,_fqr282],[10,729579100,6656871450,5237625428,2438366056,3290796862,2257180170,2242472790,1000,258978600,372334550,2218967150,5514907064,2120153784,594558400,179386910,1377441003,1377441003,251994200]⟩,⟨[_fqr489,_fqr1,_fqr19,_fqr2,_fqr20,_fqr104,_fqr78,_fqr132,_fqr13,_fqr5,_fqr6,_fqr121,_fqr276,_fqr153,_fqr363,_fqr495,_fqr155,_fqr367,_fqr412],[10,729579100,6656871450,5237625428,2438366056,3290796862,2257180170,2242472790,1000,258978600,372334550,2218967150,5514907064,2120153784,594558400,179386910,1377441003,1377441003,251994200]⟩,⟨[_fqr489,_fqr1,_fqr19,_fqr2,_fqr20,_fqr104,_fqr78,_fqr132,_fqr13,_fqr5,_fqr6,_fqr121,_fqr276,_fqr153,_fqr363,_fqr497,_fqr155,_fqr372,_fqr412],[10,729579100,6656871450,5237625428,2438366056,3290796862,2257180170,2242472790,1000,258978600,372334550,2218967150,5514907064,2120153784,594558400,179386910,1377441003,1377441003,251994200]⟩,⟨[_fqr489,_fqr1,_fqr19,_fqr2,_fqr20,_fqr104,_fqr78,_fqr132,_fqr13,_fqr5,_fqr6,_fqr121,_fqr276,_fqr153,_fqr372,_fqr363,_fqr497,_fqr155,_fqr412],[10,729579100,6656871450,5237625428,2438366056,3290796862,2257180170,2242472790,1000,258978600,372334550,2218967150,5514907064,2120153784,1377441003,594558400,179386910,1377441003,251994200]⟩,⟨[_fqr489,_fqr1,_fqr19,_fqr2,_fqr173,_fqr78,_fqr132,_fqr13,_fqr5,_fqr6,_fqr7,_fqr121,_fqr153,_fqr175,_fqr386,_fqr376,_fqr497,_fqr155,_fqr499],[30,2188737300,19970614350,25107467520,2658207999,1455124512,1411002372,3000,776935800,1117003650,1433398050,7134700800,3228930940,12999444061,1783675200,2244461280,538160730,1783675200,755982600]⟩,⟨[_fqr489,_fqr19,_fqr2,_fqr78,_fqr132,_fqr13,_fqr5,_fqr6,_fqr174,_fqr335,_fqr122,_fqr153,_fqr175,_fqr504,_fqr345,_fqr505,_fqr503,_fqr159,_fqr184],[2,938413362,1222065659,451436034,448494558,200,51795720,74466910,665690145,145915820,392960928,56713156,516214847,118911680,354357652,50398840,35877382,219709360,107632146]⟩]
private theorem _fqk23:FQ.allOk 18 _fqc23=true:=by decide +kernel
@[reducible] private noncomputable def _fqc24:List FQ.C:=[⟨[_fqr102,_fqr31,_fqr2,_fqr20,_fqr104,_fqr3,_fqr132,_fqr13,_fqr5,_fqr6,_fqr121,_fqr106,_fqr153,_fqr14,_fqr176,_fqr140,_fqr179,_fqr180,_fqr155,_fqr181],[20,635842440,4732468442,3026746724,6271275908,4564754230,3208286570,2000,575083000,1211699520,4941516920,889195340,4392748326,391115233,593578047,12747267376,248110340,571133160,1089798727,1713399480]⟩,⟨[_fqr102,_fqr2,_fqr38,_fqr3,_fqr132,_fqr13,_fqr5,_fqr6,_fqr7,_fqr121,_fqr8,_fqr106,_fqr153,_fqr175,_fqr176,_fqr140,_fqr179,_fqr180,_fqr155,_fqr182],[6,1787689209,969281523,1369426269,962485971,600,172524900,363509856,1074677760,1777096752,190752732,266758602,788910799,456494551,295407984,2706777396,74433102,171339948,444274188,514019844]⟩,⟨[_fqr102,_fqr31,_fqr2,_fqr20,_fqr104,_fqr3,_fqr132,_fqr13,_fqr5,_fqr6,_fqr121,_fqr106,_fqr153,_fqr176,_fqr183,_fqr140,_fqr179,_fqr180,_fqr184,_fqr181],[14,445089708,2999835723,1492938334,3920554856,3195327961,2245800599,1400,402558100,848189664,3459061844,622436738,2918477735,43760757,645524539,9548871536,173677238,399793212,391115233,1844904175]⟩,⟨[_fqr102,_fqr2,_fqr20,_fqr104,_fqr3,_fqr132,_fqr13,_fqr5,_fqr6,_fqr121,_fqr89,_fqr8,_fqr106,_fqr153,_fqr176,_fqr140,_fqr188,_fqr187,_fqr189,_fqr155],[1,220987849,96496708,306383107,233102252,155549788,100,28754150,60584976,233235445,9729081,31792122,44459767,214251900,49234664,694565326,12405517,28556658,24811034,134904638]⟩,⟨[_fqr333,_fqr1,_fqr19,_fqr2,_fqr20,_fqr339,_fqr3,_fqr13,_fqr5,_fqr6,_fqr340,_fqr276,_fqr356,_fqr153,_fqr14,_fqr357,_fqr358,_fqr359,_fqr360,_fqr361],[60,11924705400,14082562740,31214254224,14835638908,19699761356,227434320,6944101560,1552754100,2197523820,13150166080,23856355212,(-36648555420),26249356632,3194570280,2719238880,394180320,8212481859,8212481859,1157349240]⟩,⟨[_fqr333,_fqr1,_fqr19,_fqr2,_fqr20,_fqr339,_fqr3,_fqr13,_fqr5,_fqr6,_fqr340,_fqr276,_fqr356,_fqr153,_fqr363,_fqr15,_fqr364,_fqr359,_fqr365,_fqr366],[60,11924705400,14082562740,31214254224,14835638908,19699761356,227434320,6944101560,1552754100,2197523820,13150166080,23856355212,(-36648555420),26249356632,3194570280,2719238880,394180320,8212481859,8212481859,1157349240]⟩,⟨[_fqr333,_fqr1,_fqr19,_fqr2,_fqr20,_fqr339,_fqr3,_fqr13,_fqr5,_fqr6,_fqr340,_fqr276,_fqr356,_fqr153,_fqr363,_fqr368,_fqr369,_fqr359,_fqr370,_fqr371],[60,11924705400,14082562740,31214254224,14835638908,19699761356,227434320,6944101560,1552754100,2197523820,13150166080,23856355212,(-36648555420),26249356632,3194570280,2719238880,394180320,8212481859,8212481859,1157349240]⟩,⟨[_fqr333,_fqr1,_fqr19,_fqr2,_fqr20,_fqr339,_fqr3,_fqr13,_fqr5,_fqr6,_fqr340,_fqr276,_fqr356,_fqr153,_fqr370,_fqr363,_fqr368,_fqr369,_fqr359,_fqr371],[60,11924705400,14082562740,31214254224,14835638908,19699761356,227434320,6944101560,1552754100,2197523820,13150166080,23856355212,(-36648555420),26249356632,8212481859,3194570280,2719238880,394180320,8212481859,1157349240]⟩,⟨[_fqr333,_fqr1,_fqr19,_fqr2,_fqr339,_fqr173,_fqr3,_fqr13,_fqr5,_fqr6,_fqr340,_fqr276,_fqr356,_fqr153,_fqr175,_fqr373,_fqr374,_fqr369,_fqr359,_fqr375],[6,1192470540,1408256274,4040894502,1050507056,332250205,22743432,694410156,155275410,219752382,1315016608,546697362,(-2335854722),1653945560,1200198261,319457028,271923888,39418032,591380916,115734924]⟩,⟨[_fqr333,_fqr19,_fqr2,_fqr3,_fqr13,_fqr5,_fqr22,_fqr174,_fqr122,_fqr356,_fqr153,_fqr175,_fqr386,_fqr387,_fqr345,_fqr388,_fqr385,_fqr184,_fqr182,_fqr127],[3,438412272,1651433823,11371716,347205078,77637705,109876191,876386265,265715865,(-1832427771),764969041,920002828,159728514,135961944,386270007,57867462,19709016,411425382,59127048,(-596235270)]⟩,⟨[_fqr333,_fqr19,_fqr2,_fqr3,_fqr13,_fqr5,_fqr22,_fqr88,_fqr122,_fqr356,_fqr153,_fqr386,_fqr387,_fqr388,_fqr385,_fqr184,_fqr182,_fqr346,_fqr129,_fqr389],[6,702358292,1637328242,22743432,694410156,155275410,219752382,3505545060,705897982,(-3664855542),1529938082,319457028,271923888,115734924,39418032,2619239857,118254096,(-375049834),397490180,1796389093]⟩,⟨[_fqr333,_fqr19,_fqr2,_fqr3,_fqr13,_fqr5,_fqr22,_fqr89,_fqr174,_fqr356,_fqr153,_fqr175,_fqr387,_fqr388,_fqr385,_fqr182,_fqr346,_fqr129,_fqr190,_fqr390],[6,1408256274,5797123107,22743432,694410156,155275410,219752382,2759971326,372786867,(-904884216),609947640,3945702405,271923888,115734924,39418032,118254096,(-375049834),397490180,319457028,503393736]⟩,⟨[_fqr333,_fqr19,_fqr2,_fqr3,_fqr13,_fqr5,_fqr22,_fqr174,_fqr335,_fqr122,_fqr356,_fqr153,_fqr175,_fqr386,_fqr387,_fqr388,_fqr385,_fqr184,_fqr182,_fqr348],[3,438412272,1651433823,11371716,347205078,77637705,109876191,876386265,209965263,265715865,(-1832427771),764969041,920002828,159728514,135961944,57867462,19709016,411425382,59127048,386270007]⟩,⟨[_fqr489,_fqr19,_fqr2,_fqr20,_fqr104,_fqr78,_fqr132,_fqr13,_fqr5,_fqr6,_fqr121,_fqr335,_fqr356,_fqr14,_fqr386,_fqr345,_fqr500,_fqr501,_fqr155,_fqr181],[10,6656871450,5237625428,2438366056,3290796862,4377333954,4362626574,1000,258978600,372334550,2218967150,729579100,4240307568,259266527,335291873,6244486164,251994200,179386910,839280273,538160730]⟩,⟨[_fqr489,_fqr19,_fqr2,_fqr104,_fqr78,_fqr132,_fqr13,_fqr5,_fqr6,_fqr121,_fqr89,_fqr174,_fqr335,_fqr356,_fqr386,_fqr345,_fqr500,_fqr501,_fqr155,_fqr182],[13,8653932885,5970764266,3549257677,5078433075,5059313481,1300,336672180,484034915,2163185683,386053340,889180748,948452830,4674251048,772925920,8015768098,327592460,233202983,1428110840,699608949]⟩,⟨[_fqr489,_fqr19,_fqr2,_fqr104,_fqr78,_fqr132,_fqr13,_fqr5,_fqr6,_fqr121,_fqr89,_fqr174,_fqr335,_fqr356,_fqr386,_fqr345,_fqr502,_fqr503,_fqr182,_fqr155],[13,8653932885,6175798246,3617602337,5051095211,5031975617,1300,336672180,484034915,2272537139,645763048,595298710,948452830,4879285028,772925920,8193464214,327592460,233202983,655184920,1472534869]⟩]
private theorem _fqk24:FQ.allOk 19 _fqc24=true:=by decide +kernel
@[reducible] private noncomputable def _fqc25:List FQ.C:=[⟨[_fqr333,_fqr19,_fqr2,_fqr20,_fqr339,_fqr3,_fqr13,_fqr5,_fqr6,_fqr340,_fqr335,_fqr356,_fqr153,_fqr357,_fqr373,_fqr374,_fqr345,_fqr379,_fqr380,_fqr359,_fqr381],[60,14082562740,31214254224,14835638908,19699761356,227434320,6944101560,1552754100,2197523820,13150166080,11924705400,(-36648555420),26249356632,1198566741,3194570280,1520672139,35781060612,1157349240,394180320,7029940899,1182540960]⟩,⟨[_fqr333,_fqr19,_fqr2,_fqr20,_fqr339,_fqr3,_fqr13,_fqr5,_fqr6,_fqr340,_fqr335,_fqr356,_fqr153,_fqr373,_fqr374,_fqr382,_fqr345,_fqr379,_fqr380,_fqr359,_fqr383],[42,9857793918,20891124564,8467240450,12351552860,159204024,4860871092,1086927870,1538266674,9205116256,8347293780,(-25653988794),17895122946,2236199196,1532679147,370788069,26964449214,810144468,275926224,5389167279,1198566741]⟩,⟨[_fqr333,_fqr19,_fqr2,_fqr339,_fqr173,_fqr3,_fqr13,_fqr5,_fqr6,_fqr7,_fqr340,_fqr335,_fqr356,_fqr153,_fqr373,_fqr374,_fqr345,_fqr384,_fqr385,_fqr383,_fqr359],[3,704128137,1552469211,81316015,140574065,11371716,347205078,77637705,109876191,2041337115,1337954009,596235270,(-1270131511),956910919,159728514,135961944,1805540031,57867462,19709016,115734924,354817506]⟩]
private theorem _fqk25:FQ.allOk 20 _fqc25=true:=by decide +kernel
end _FQCerts



section
set_option linter.all false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cost700x92q4:MixRules62 .psi 64 ⟨1605016368,1216364328,-1615945489,320828657,999914474,-1320727132,-258686936,0,44459767,1288935010,28754150,60584976,-528375681,100,49234664,0,28556658⟩ 12405517:=by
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
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 0 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 z0x3 d0x3)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 1 ζ h.q.hc h.q.hi h.bi h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 z0x3 d0x3 d0x4)
  ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.pos ut erz az z0x0 z0x1 d0x1 d1x0 d2x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d2x0)
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x1 d2x0 d3x1)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 2 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d0x1 d1x0 d3x2 d3x3 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 4 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit re ut erz z0x0 z0x1 d0x1 d1x0 d4x1)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d1x0 d3x2 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d4x0)
      ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d5x0)
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d5x0)
        ·rcases h.zero67 with d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d6x0)
         ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d6x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 8 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz ut erz hz.hw z0x0 z0x1 d0x1 d1x0 d3x3 d4x0 d5x0 d6x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 9 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz ut ezr erz z0x0 z0x1 d0x1 d1x0 d3x3 d4x0 d5x0 d6x1)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 10 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz ut ezr erz z0x0 z0x1 d0x1 d1x0 d3x3 d4x0 d5x0 d6x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 11 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz ut ezr erz z0x0 z0x1 d0x1 d1x0 d3x3 d4x0 d5x0 d6x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 12 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz ut ezr erz z0x0 z0x1 d0x1 d1x0 d3x3 d4x0 d5x0 d6x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 14 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d4x0 d5x0 d5x1)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 15 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d1x0 d3x3 d4x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d5x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 16 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d0x1 d3x3 d4x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 17 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d0x1 d1x0 d3x2 d3x3)
      ·rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases h.zero67 with d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d6x0)
         ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d6x0)
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d7x0)
          ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 18 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d1x0 d3x3 d6x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 4 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit re ut erz z0x0 z0x1 d0x1 d1x0 d7x1)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 19 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d1x0 d3x3 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d7x0)
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d7x0)
          ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 20 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz re ut erz z0x0 z0x1 d0x1 d1x0 d5x0 d6x0 d6x1 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 21 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x0 d7x0 d7x1)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 22 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz ut ez erz hz.hw z0x0 z0x1 d0x1 d1x0 d3x3 d5x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 23 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz h.limit ut ez erz hz.hw z0x0 z0x1 d0x1 d1x0 d5x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 24 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz h.limit ut ez erz hz.hw z0x0 z0x1 d0x1 d1x0 d5x0 d7x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 25 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz ut ez erz hz.hw z0x0 z0x1 d0x1 d1x0 d3x3 d5x0 d6x0)
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d7x0)
          ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 26 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz re ut erz z0x0 z0x1 d0x1 d1x0 d3x3 d5x0 d6x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 27 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz h.limit ut ez erz hz.hw z0x0 z0x1 d0x1 d1x0 d5x0 d7x1)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 22 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz ut ez erz hz.hw z0x0 z0x1 d0x1 d1x0 d3x3 d5x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 23 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz h.limit ut ez erz hz.hw z0x0 z0x1 d0x1 d1x0 d5x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 24 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz h.limit ut ez erz hz.hw z0x0 z0x1 d0x1 d1x0 d5x0 d7x0)
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d7x0)
          ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 28 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz re ut erz z0x0 z0x1 d0x1 d1x0 d3x3 d5x0 d6x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 27 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz h.limit ut ez erz hz.hw z0x0 z0x1 d0x1 d1x0 d5x0 d7x1)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 19 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d1x0 d3x3 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 23 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz h.limit ut ez erz hz.hw z0x0 z0x1 d0x1 d1x0 d5x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 24 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz h.limit ut ez erz hz.hw z0x0 z0x1 d0x1 d1x0 d5x0 d7x0)
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 29 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 z0x1 d0x0 d0x1 d3x3 d4x0 d5x0 d5x1 d5x5 ve vr)
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d5x0)
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 30 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ezr z0x0 z0x1 d0x1 d4x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 31 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ezr z0x0 z0x1 d0x1 d4x0 d5x1)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 0 ζ h.q.hc h.q.hL h.q.hi h.q.hr h.bi h.cz h.pay.pole.1 un av ue ezr z0x0 z0x1 d0x1 d4x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 1 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ezr z0x0 z0x1 d0x1 d4x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ue ezr z0x0 z0x1 d0x1 d4x0 d5x0)
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d5x0)
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d1x0 d3x3 d4x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x1)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d0x1 d1x0 d3x3 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d5x0)
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 8 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz re ut ezr erz z0x0 z0x1 d0x1 d1x0 d3x3 d4x1 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 9 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x1)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 10 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz hz.hw z0x0 z0x1 d0x1 d1x0 d3x3 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 11 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw z0x0 z0x1 d0x1 d1x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d5x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 12 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz hz.hw z0x0 z0x1 d0x1 d1x0 d3x3 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d5x0)
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 13 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz re ut ezr erz z0x0 z0x1 d0x1 d1x0 d3x3 d4x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 9 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x1)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 10 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz hz.hw z0x0 z0x1 d0x1 d1x0 d3x3 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 11 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw z0x0 z0x1 d0x1 d1x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d5x0)
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 14 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz re ut ezr erz z0x0 z0x1 d0x1 d1x0 d3x3 d4x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 9 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x1)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d0x1 d1x0 d3x3 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x0)
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.bi h.cz h.pay.floor ezr erz z0x0 z0x1 d0x1 d2x1)
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 16 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.pay.pos ut erz az z0x0 z0x1 d0x1 d0x2 d1x0 d2x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d2x0)
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 17 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x1 d0x2 d2x0 d3x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 18 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.limit ut erz z0x0 z0x1 d0x1 d0x2 d1x0 d3x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 19 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.bi h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x1 d0x2 d3x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 20 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi ut ez erz z0x0 z0x1 d0x1 d0x2 d1x0 d3x2 d3x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 21 ζ h.q.hc h.q.hL h.q.hi h.bi h.limit h.pay.pole.1 un ue ez ezr z0x0 z0x1 d0x1 d0x2 d2x0 d3x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 22 ζ h.q.hc h.q.hL h.q.hi h.bi h.limit h.pay.pole.1 un ue ez ezr erz z0x0 z0x1 d0x1 d0x2 d3x3)
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 23 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.bi h.pay.floor ezr erz z0x0 z0x1 d0x1 d0x2 d2x1)
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d0x0 d2x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 24 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit ut rb ez ezr z0x0 z0x1 d0x0 d1x1 d2x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 25 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d2x3)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 26 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x1 d2x3)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 27 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d0x0 d1x1 d2x2 d2x3)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 28 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un rb ez ezr z0x0 z0x1 d1x1 d2x3)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 29 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x1 d2x3)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d0x0 d1x0)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 30 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.bi h.cz h.pay.floor ezr erz z0x0 z0x1 d1x1 d2x1)
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d0x0 d1x0)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 31 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz h.pay.floor ez ezr erz az hz.hw z0x0 z0x1 d1x1 d2x1)
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.pay.pole.1 av ez ezr erz z0x0 z0x1 d0x0 d1x1)
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 2 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 d0x2)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 3 ζ h.q.hc h.q.hL h.q.hi h.bi h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 d0x1 d0x2)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 4 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos ut uv uk ez kz kwz z0x1 d0x0 d0x1)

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
    ·rcases splitGap53 h.q.hp (by decide) (63) with d2x0|d2x0
     ·rcases step53 p (2509) with d3x0|d3x0
      ·rcases splitMultiple53 hb0 (by decide) (-49) with d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.pay.floor d2x0 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 0 ζ h.q.hL h.q.he.2 h.q.hv.2 h.q.ha h.bi h.cz h.pay.pole.1 h.pay.floor un uk cm hg z0x1 d0x0 d1x1 d2x0 d4x0)
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·rcases step53 w (-646) with d5x0|d5x0
        ·rcases splitMultiple53 hb0 (by decide) (-49) with d6x0|d6x0
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 1 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.hK h.bi h.cz ut cm lf z0x1 d0x0 d1x1 d2x0 d4x0 d6x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 2 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz ut cm hg lf z0x1 d0x0 d1x1 d2x0 d4x0 d5x0 d6x0)
        ·rcases splitMultiple53 hb0 (by decide) (-49) with d6x0|d6x0
         ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.hK d2x0 d5x0 d6x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 3 ζ h.q.hL h.q.he.2 h.q.hv.2 h.q.hK h.bi h.cz ut cm hg z0x1 d0x0 d1x1 d2x0 d3x0 d4x0 d6x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 1 ζ h.q.hL h.q.hv.2 h.q.hK h.bi h.cz h.pay.floor av uk cm hg ie z0x1 d0x0 d1x1 d3x0 d4x1 d4x2)
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 2 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hK h.b0 h.bi h.cz h.pay.pole.1 h.pay.floor av uk ie lf z0x1 d1x1 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 3 ζ h.q.hL h.q.he.2 h.q.hv.2 h.q.hK h.b0 h.bi h.cz h.pay.pole.1 h.pay.floor av uk lf z0x1 d0x0 d1x1 d3x0 d3x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 4 ζ h.q.hL h.q.he.2 h.q.hv.2 h.q.hK h.b0 h.bi h.cz h.pay.pole.1 h.pay.floor av uk lf z0x1 d0x0 d1x1 d3x0 d3x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 5 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.pole.1 h.pay.floor un av uk lf z0x1 d0x0 d1x1 d3x0 d3x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 4 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm hg z0x1 d0x0 d1x0 d1x2)
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 6 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 7 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x2)
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·obtain ⟨d1x0,d1x1,d1x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
    rcases hf with d2x0|d2x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 5 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm hg z0x0 z0x1 d1x2 d2x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 8 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d1x2 d2x0)
   ·rcases hf with d1x0|d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 2 d0x0 d2x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 6 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv z0x0 z0x1 d0x0 d1x0 d2x1 d3x2)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 7 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv z0x0 z0x1 d1x0 d2x0 d2x1 d3x2)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 8 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv z0x0 z0x1 d1x0 d2x0 d2x1 d3x2)
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 2 d0x0 d2x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 9 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 10 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d1x0 d2x0 d2x1 d3x2)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 11 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d1x0 d2x0 d2x1 d3x2)
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 1 z0x0 d0x0)
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 9 ζ h.q.hi h.bi h.so h.cz h.pay.pos ut uv cm hg ie gr her z0x0 z0x2 d0x1 d1x2)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 2 d0x0 d1x0)
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 3 d0x0 d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 12 ζ h.q.hL h.q.hv.2 h.b0 h.bi h.cz h.pay.floor ut uv av cm ie gr her hw z0x2 d0x0 d1x1)
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 13 ζ h.q.hL h.q.hv.2 h.b0 h.bi h.cz h.pay.floor ut uv av cm ie gr her hw z0x0 z0x2 d0x1)
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 14 ζ h.q.hL h.q.hv.2 h.b0 h.bi h.cz h.pay.floor ut uv av cm ie gr her hw z0x0 z0x1 d0x1)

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
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk22 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg hs hL wax1 d0x0 d2x0 d2x1)
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 15 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos ut uv hg hs hL wax0 wax1 d1x0 d2x1)
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 16 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos ut uv hg hs hL wax1 d0x0 d3x0 d3x1)
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 16 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos ut uv hg hs hL wax1 d0x0 d3x0 d3x1)
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 0 hg d1x1 d3x0)
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 0 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk22 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3)
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 17 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos ut uv hg hs wax0 wax1 wax3 d1x0 d2x3)
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 18 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos ut uv hg hs wax1 wax3 d0x0 d3x0 d3x3)
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 18 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos ut uv hg hs wax1 wax3 d0x0 d3x0 d3x3)
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 1 hg d1x1 d3x0)
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 1 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk22 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3)
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk22 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3)
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk22 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax3 d2x0 d3x3)
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 19 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos ut uv hs g0x0 wax1 wax3 d0x0 d1x0 d3x3)
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 2 hg d1x1 d3x0)
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 2 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk22 4 ζ h.q.hc h.q.hi h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 av uk ur ue hs rv lmu2 g0x0 wax2 d0x0 d2x2)
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk22 4 ζ h.q.hc h.q.hi h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 av uk ur ue hs rv lmu2 g0x0 wax2 d0x0 d2x2)
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk22 4 ζ h.q.hc h.q.hi h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 av uk ur ue hs rv lmu g0x0 wax2 d1x0 d2x2)
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 10 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ut uk ur ue hs rv g0x0 wax0 wax2 d2x2)
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk24 0 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hs hL lmu2 g0x0 y2 y d0x0 d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk24 1 ζ h.q.hi h.q.hr h.bi h.so h.cz h.pay.pos h.pay.pole.1 un av ue cm hs rv lmu2 g0x0 y2 y d0x0 d1x0)
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk24 2 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hs lmu2 lmu g0x0 y2 y d0x0 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk22 5 ζ h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos ut uv cm hs lmu2 g0x0 y2 y d0x0 d1x0 d2x0)
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk24 3 ζ h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av uk ue cm hs lmu g0x0 y2 y d1x1 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk22 6 ζ h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut ur ue cm hs rv g0x0 y2 y d1x0 d1x1 d2x0)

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
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 20 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg ie la hw high.eq wax0 wax1 wax2 d0x2)
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases step53 w (70) with d1x0|d1x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 21 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un av hg la high.eq wax1 d0x1 d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 22 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av high.eq g0x0 wax0 wax1 d0x1 d1x0)
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 23 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg la high.eq wax0 wax1 wax3 d0x3)
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (22) with d1x0|d1x0
    ·rcases step53 r (44) with d2x0|d2x0
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 24 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos ut av hg la high.eq wax0 wax2 d0x2 d1x0 d2x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 25 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos ut av ie high.eq g0x0 wax0 wax2 d0x2 d1x0)
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 26 ζ h.q.hc h.q.hi h.bi h.cz h.pay.floor uv av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d2x1)
    ·rcases splitGap53 h.q.hp (by decide) (20) with d2x0|d2x0
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d2x0)
     ·rcases step53 r (42) with d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 0 h.q.ha hg high.eq d1x1 d2x0 d3x0)
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 e (0) with d5x0|d5x0
        ·rcases splitGap53 h.q.hp (by decide) (21) with d6x0|d6x0
         ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 3 d3x0 d5x0 d6x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 27 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x3 d4x0 d6x0)
        ·rcases step53 p (158) with d6x0|d6x0
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 28 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x3 d6x0)
         ·rcases step53 k (53) with d7x0|d7x0
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 29 ζ h.q.hc h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x2 d3x0 d4x0 d5x0 d6x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 30 ζ h.q.hc h.q.hi h.bi h.cz ut high.eq g0x0 wax1 wax2 d0x2 d1x0 d1x2 d1x3 d3x0 d4x0 d5x0 d7x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 31 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d1x3 d4x0 d4x1 d4x5)
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 b (0) with d3x0|d3x0
      ·rcases step53 i (0) with d4x0|d4x0
       ·rcases step53 k (53) with d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 5 lm high.eq g0x0 wax0 d1x1 d2x0 d4x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x3 d2x0 d3x0 d5x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 4 h.q.he.2 d1x1 d2x0 d4x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 0 h.q.he.2 h.bi d1x1 d2x0 d3x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 2 h.q.he.2 h.q.hi high.w2 d1x2 d2x0 d2x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 1 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x3)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 1 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x3)
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 2 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.floor uv av ie lm high.eq high.w2 g0x0 wax0 y7 d1x1 d2x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 3 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz ut lm high.eq high.w2 g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 4 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.cz ut ie lm high.eq high.w2 high.w5 g0x0 wax0 y7 d0x0 d0x3 d1x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1)
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 6 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.floor uv av ie lm high.eq high.w2 g0x0 wax1 ge8 d1x1 d2x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 7 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x1 d0x2 d0x3 d1x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 8 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.cz ut ie lm high.eq high.w2 high.w5 g0x0 wax1 ge8 d0x0 d0x3 d1x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 10 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq g0x0 g0x1 y y2 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 11 ζ h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq g0x0 g0x1 y y2 d0x0 d0x1)
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 12 ζ h.q.hL h.q.he.1 h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 g0x1 y y2 d0x0 d1x0 d3x1)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 13 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz ut high.eq high.w2 g0x0 g0x1 y y2 d0x0 d2x0 d2x1 d2x3)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 14 ζ h.q.hL h.q.he.2 h.q.ha h.bi h.cz ut lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d2x0 d2x1 d2x3)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 15 ζ h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d2x0 d2x1 d2x3)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 15 ζ h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d2x0 d2x1 d2x3)
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x4 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 16 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x5 d2x3)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 3 h.q.he.2 h.q.hi high.w2 d1x0 d1x1 d2x2)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 4 ie high.w2 d1x0 d1x1 d2x1)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 4 ie high.w2 d1x0 d1x1 d2x1)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 17 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq g0x0 g0x1 y y2 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 18 ζ h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 av lm la high.w2 g0x0 g0x1 y y2 d0x0 d0x1)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 19 ζ h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor ut av ie lm high.eq high.w2 g0x0 g0x1 y y2 d0x0)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 20 ζ h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un av lm high.eq high.w2 g0x0 g0x1 y y2)
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cost701x105q0:MixRules62 .aux 32 ⟨1836495974,1832705402,-1721865895,610809257,811668088,-1422461345,-154159784,0,198745090,1657170724,25879235,36625397,-697391661,115735026,53242838,45320648,6569672⟩ 19289154:=by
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
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 11 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 un ue ezr erz kz z0x0 z0x1 z0x2 z0x3 d0x3)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 12 ζ h.q.hc h.q.hi h.bi h.pay.pos h.pay.pole.1 un ue ezr erz kz z0x0 z0x1 z0x2 z0x3 d0x3 d0x4)
  ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.pay.pos av ezr erz z0x0 z0x1 d0x1 d1x0 d3x1)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 22 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.so h.cz h.limit h.pay.pos ut ez z0x0 z0x1 d0x1 d1x0 d2x0 d2x1)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 23 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d2x0 d2x3)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 24 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x1 d1x0 d2x3)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 25 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz z0x0 z0x1 d0x1 d1x0 d2x0 d2x2 d2x3)
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d2x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d3x0)
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d2x0 d5x0)
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 26 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d2x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 27 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d2x0 d5x1)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 28 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d1x0 d2x0 d2x3 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 29 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d2x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 30 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d2x0 d5x0)
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 0 h.q.he.1 h.q.hv.2 z0x0 d1x0 d2x2 d4x0 vr vw)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 31 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi h.cz ut ez erz z0x0 z0x1 d0x1 d1x0 d2x0 d2x2 d2x3 d3x0)
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d2x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d3x0)
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d2x0 d5x0)
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 26 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d2x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 27 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d2x0 d5x1)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d1x0 d2x0 d2x3 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 29 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d2x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 30 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d2x0 d5x0)
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 0 h.q.he.1 h.q.hv.2 z0x0 d1x0 d2x2 d4x0 vr vw)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi h.cz ut ez erz z0x0 z0x1 d0x1 d1x0 d2x0 d2x2 d2x3 d3x0)
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.pay.floor av ezr erz z0x0 z0x1 d0x1 d2x1)
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz av ezr erz z0x0 z0x1 d0x1 d1x0 d3x1)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x1 d1x0 d2x1)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d2x3)
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d2x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d3x0)
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d2x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 7 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d3x0 d4x1)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d2x0 d2x2 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d4x0)
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d2x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 11 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d0x1 d2x3 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 12 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz re ut erz z0x0 z0x1 d0x1 d2x0 d3x0 d4x1)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.bi h.cz ut erz z0x0 z0x1 d0x1 d2x0 d2x3 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d2x0 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d2x0 d3x0 d4x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 16 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.ha h.bi h.cz ut ue ezr erz z0x0 z0x1 d0x1 d2x0 d2x2 d2x3)
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d2x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 17 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit re ut erz z0x0 z0x1 d0x1 d2x0 d3x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 18 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d2x0 d2x3 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d3x0)
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d2x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 17 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit re ut erz z0x0 z0x1 d0x1 d2x0 d3x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 19 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d2x0 d2x3 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d3x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 20 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.ha h.bi h.pay.pos h.pay.pole.1 h.pay.floor un ezr erz hz.hw z0x0 z0x1 d0x1 d0x2)
  ·obtain ⟨d0x0,d0x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.pay.floor av rb ez ezr erz z0x0 z0x1 d0x1)
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut rb ez erz z0x0 z0x1 d0x0 d1x1)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d0x0 d1x0)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.bi h.cz h.pay.floor ur ezr erz z0x0 z0x1 d1x1 d2x1)
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (3) with d1x0|d1x0
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 5 h.q.hv.1 ez kwz z0x0 d1x0)
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 4 d3x0 d4x0 d5x0)
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 14 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos kwz z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d5x0 d6x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos ez z0x0 z0x1 d0x1 d0x2 d3x0 d5x0 d6x0)
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 r (8) with d6x0|d6x0
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 16 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.bi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d1x0 d2x0 d3x0 d6x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk22 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ay z0x1 d0x0 d0x1 d0x2 d2x0 d3x0 d4x1 d5x0 d6x0)
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 17 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kwz z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d6x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 18 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ez z0x0 z0x1 d0x1 d0x2 d3x0 d6x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 23 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d2x0 d3x0 d4x1 d4x2)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 23 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d2x0 d3x0 d4x1 d4x2)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 23 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d2x0 d3x0 d4x1 d4x2)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 24 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d2x0 d3x0 d4x1 d4x2 d4x3)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 25 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d2x0 d3x0 d4x1 d4x2 d4x3)
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d3x1 d4x0)
       ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d3x1 d5x0)
        ·rcases step53 T (10) with d6x0|d6x0
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 26 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz uk z0x0 z0x1 d0x1 d0x2 d1x0 d2x0 d3x0 d3x2 d5x1 d6x0)
         ·rcases splitGap53 h.modT (by decide) (2) with d7x0|d7x0
          ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 5 um d6x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 19 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos uk z0x0 z0x1 d0x1 d0x2 d1x0 d2x0 d3x0 d7x0)
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 20 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kz z0x0 z0x1 d0x1 d0x2 d1x0 d2x0 d2x5 ve)
   ·rcases splitGap53 h.q.hp (by decide) (3) with d1x0|d1x0
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 5 h.q.hv.1 ez kwz z0x0 d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 21 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.pay.pos ut uv uk ez kz z0x0 z0x1 d0x1 d0x2 d1x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos ut uk ez kz kwz z0x1 d0x0 d0x1)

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
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 27 ζ h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv uk cm hg ie z0x1 d0x0 d1x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 28 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x1 d0x0 d1x0 d1x2)
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk22 8 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk22 9 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x0 z0x1 d0x0 d1x2)
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·obtain ⟨d1x0,d1x1,d1x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
    rcases hf with d2x0|d2x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 29 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x0 z0x1 d0x0 d1x2 d2x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk22 10 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x0 z0x1 d0x0 d1x2 d2x0)
   ·rcases hf with d1x0|d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 3 d0x0 d2x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 30 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ie z0x0 z0x1 d0x0 d1x0 d2x1 d3x2)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 31 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ie z0x0 z0x1 d1x0 d2x0 d2x1 d3x2)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk20 0 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ie z0x0 z0x1 d1x0 d2x0 d2x1 d3x2)
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 3 d0x0 d2x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk22 11 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk22 12 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d1x0 d2x0 d2x1 d3x2)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk22 13 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d1x0 d2x0 d2x1 d3x2)
  ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk20 1 ζ h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x0 z0x2 d0x1 d0x2 d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk22 14 ζ h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 un av cm hg ef z0x0 z0x2 d0x1 d0x2 d1x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk22 15 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.pole.1 h.pay.floor uv av cm ie gr her hw z0x2 d0x0 d0x1)
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk22 16 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.pole.1 h.pay.floor uv av cm ie gr her hw z0x0 z0x2 d0x1)
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk22 17 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.pole.1 h.pay.floor uv av cm ie gr her hw z0x0 z0x1 d0x1)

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
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk24 4 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg hk hs hL hX wax1 d0x0 d2x0 d2x1)
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk22 18 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos ut uv hg ie hk hs hL hX wax0 wax1 d1x0 d2x1)
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk22 19 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos ut uv hg ie hk hs hL hX wax1 d0x0 d2x0 d2x1)
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk22 19 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos ut uv hg ie hk hs hL hX wax1 d0x0 d2x0 d2x1)
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk24 5 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg hk hs wax1 wax2 wax3 d0x0 d2x0 d2x3)
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk22 20 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos ut uv hg ie hk hs wax0 wax1 wax2 wax3 d1x0 d2x3)
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk22 21 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos ut uv hg ie hk hs wax1 wax2 wax3 d0x0 d2x0 d2x3)
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk22 21 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos ut uv hg ie hk hs wax1 wax2 wax3 d0x0 d2x0 d2x3)
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk24 6 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg hk hs wax1 wax2 wax3 d0x0 d2x0 d2x3)
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk24 6 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg hk hs wax1 wax2 wax3 d0x0 d2x0 d2x3)
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk24 7 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg hk hs wax0 wax1 wax2 wax3 d1x0 d2x3)
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk22 22 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos ut uv hg ie hk hs wax1 wax2 wax3 d0x0 d2x0 d2x3)
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk24 8 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 av hg hk hs rv lmu2 xmu2 wax2 d0x0 d2x2)
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk24 8 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 av hg hk hs rv lmu2 xmu2 wax2 d0x0 d2x2)
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk24 8 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 av hg hk hs rv lmu xmu wax2 d1x0 d2x2)
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk20 2 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos ut uk ur hk hs rv g0x0 wax0 wax1 wax2 d2x2)
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f20 _fqk25 0 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av cm hk hs hX lmu2 xmu2 g0x0 y2 y d0x0 d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f20 _fqk25 1 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av cm hk hs lmu2 xmu2 xmu g0x0 y2 y d0x0 d1x0)
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f20 _fqk25 2 ζ h.q.he.1 h.q.hi h.q.ha h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 un av cm hk hs lmu xmu g0x0 y2 y d0x0 d1x0)
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 3 g0x0 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk24 9 ζ h.q.he.1 h.q.hi h.bi h.cz h.pay.pos ut ur ie hk hs rv lmu2 xmu2 g0x0 y2 y d0x0 d1x0 d2x1)
     ·rcases nearDiv53 nuq2 with d3x0|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk24 10 ζ h.q.he.1 h.q.hi h.bi h.cz h.pay.pos ut uv ie hk hs lmu2 xmu2 y2 y d0x0 d1x0 d2x0 d2x1 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk24 11 ζ h.q.he.1 h.q.hi h.bi h.cz h.pay.pos ut uk ur hk hs rv xmu2 y2 y d1x0 d2x0 d2x1 d3x0 d3x1)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk24 12 ζ h.q.he.1 h.q.hi h.bi h.cz h.pay.pos ut ur cm ie hk hs rv lmu2 xmu2 y2 y d0x0 d1x0 d2x1)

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
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 6 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 7 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk22 23 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hw high.eq wax0 wax1 wax2 d0x2)
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk22 24 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg high.eq wax0 wax1 d0x1)
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk22 25 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg high.eq wax0 wax1 wax2 wax3 d0x3)
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (22) with d1x0|d1x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d1x0 d2x0)
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (11) with d4x0|d4x0
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk22 26 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 hg la high.eq wax0 wax1 wax2 d0x2 d1x0 d2x0 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk20 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 wax2 d0x2 d2x0 d3x0 d4x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk22 27 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 d0x2 d3x1 d3x2)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk22 28 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax1 wax2 d0x2 d2x0 d2x1 d2x5)
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d2x0 d3x0)
      ·rcases splitGap53 h.q.hp (by decide) (10) with d4x0|d4x0
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk22 29 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.bi h.cz h.pay.pos av lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d3x1 d4x0)
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases splitGap53 h.modT (by decide) (10) with d6x0|d6x0
         ·rcases step53 p (18) with d7x0|d7x0
          ·rcases step53 a (1) with d8x0|d8x0
           ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 0 h.q.he.1 h.q.hi un high.eq g0x0 wax0 d3x1 d4x0 d6x0 d7x0 d8x0)
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d9x0|d9x0
            ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 6 ay d8x0 d9x0)
            ·rcases step53 k (26) with d10x0|d10x0
             ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 0 h.q.hv.1 un ie lm high.eq high.w5 g0x0 wax0 d3x1 d6x0 d7x0 d10x0)
             ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk22 30 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d3x1 d5x0 d6x0 d7x0 d10x0)
          ·rcases step53 k (26) with d8x0|d8x0
           ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk22 31 ζ h.q.hc h.q.hX h.q.hv.1 h.bi h.cz ie high.eq high.w5 g0x0 wax0 wax1 wax2 d0x2 d3x1 d4x0 d5x0 d6x0 d8x0)
           ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk23 0 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d3x1 d4x0 d5x0 d6x0 d8x0)
         ·rcases step53 k (26) with d7x0|d7x0
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk23 1 ζ h.q.hc h.q.hX h.q.hv.1 h.bi h.cz h.pay.pos ie high.eq high.w5 g0x0 wax0 wax1 wax2 d0x2 d3x1 d4x0 d5x0 d7x0)
          ·rcases step53 T (46) with d8x0|d8x0
           ·rcases splitGap53 h.modT (by decide) (11) with d9x0|d9x0
            ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk23 2 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d3x1 d4x0 d5x0 d7x0 d9x0)
            ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 7 un d8x0 d9x0)
           ·rcases splitGap53 h.modT (by decide) (11) with d9x0|d9x0
            ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 8 d5x0 d8x0 d9x0)
            ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk23 3 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d4x0 d5x0 d7x0 d9x0)
        ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk23 4 ζ h.q.hc h.q.hX h.bi h.cz h.pay.pos h.pay.floor um lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d3x1 d5x2 d6x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk23 5 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor um high.eq high.w5 g0x0 wax0 wax1 wax2 d0x2 d1x0 d3x1 d6x0)
     ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
      ·rcases step53 p (53) with d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 2 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq g0x0 wax0 d2x1 d2x3 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk23 6 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.bi h.cz ut hg lm high.eq wax0 wax1 wax2 d0x2 d1x0 d2x0 d3x0 d4x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk23 7 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0 d2x1 d2x3 d3x0)
     ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 6 h.q.he.2 h.q.ha hg lm d1x0 d2x1 d3x0)
      ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d2x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 1 h.q.hi high.eq g0x0 d1x0 d2x1 d2x2 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk23 8 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0 d2x1 d4x1 d4x2 d4x3)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk23 9 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0 d2x1 d3x0 d4x3)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk23 10 ζ h.q.hc h.q.hX h.q.he.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0 d2x1 d2x3)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk23 10 ζ h.q.hc h.q.hX h.q.he.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0 d2x1 d2x3)
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x4 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk23 11 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x5 d2x3)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 3 h.q.he.2 h.q.hi high.w2 d1x0 d1x1 d2x2)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 4 ie high.w2 d1x0 d1x1 d2x1)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 4 ie high.w2 d1x0 d1x1 d2x1)
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
     exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk23 12 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.floor ut uv av ie lm high.eq high.w2 g0x0 wax0 y7 d0x1)
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk23 13 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.floor uv av ie lm high.eq high.w2 g0x0 wax1 ge8 d1x1 d2x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk23 14 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz ut lm high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1)
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk23 15 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.ha h.bi h.cz ut lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x0 d2x1)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk23 16 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk23 16 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk23 17 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av high.eq high.w2 g0x0 g0x1 y y2)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk23 18 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av high.eq high.w2 g0x0 g0x1 y y2)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk23 19 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av high.eq high.w2 g0x0 g0x1 y y2)
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cost701x80q0:MixRules62 .psi 32 ⟨1832550515,1834021253,-1723110739,448494558,975007158,-1423485716,-309317013,0,72957910,2089172861,25897860,37233455,-550462096,100,59455840,0,17938691⟩ 25199420:=by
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
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 5 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 z0x3 d0x3)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 6 ζ h.q.hc h.q.hi h.b0 h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 z0x3 d0x3 d0x4)
  ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 23 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.b0 h.cz h.pay.pos ezr erz z0x0 z0x1 d0x1 d1x0 d3x1)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 24 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.b0 h.cz h.limit h.pay.pos ut ez z0x0 z0x1 d0x1 d1x0 d2x0 d2x1)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 25 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d2x0 d2x3)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 26 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x1 d1x0 d2x3)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 27 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 h.cz re ut erz z0x0 z0x1 d0x1 d1x0 d2x0 d2x2 d2x3)
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d2x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d3x0)
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d2x0 d5x0)
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 28 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d2x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 29 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d2x0 d5x1)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 30 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz ut erz z0x0 z0x1 d0x1 d1x0 d2x0 d2x3 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 31 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d2x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d2x0 d5x0)
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 0 h.q.he.1 h.q.hv.2 z0x0 d1x0 d2x2 d4x0 vr vw)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 1 ζ h.q.hc h.q.hL h.q.hv.2 h.b0 h.cz ut ez erz z0x0 z0x1 d0x1 d1x0 d2x0 d2x2 d2x3 d3x0)
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d2x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d3x0)
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d2x0 d5x0)
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 28 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d2x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 29 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d2x0 d5x1)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz ut erz z0x0 z0x1 d0x1 d1x0 d2x0 d2x3 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 31 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d2x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d2x0 d5x0)
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 0 h.q.he.1 h.q.hv.2 z0x0 d1x0 d2x2 d4x0 vr vw)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 3 ζ h.q.hc h.q.hL h.q.hv.2 h.b0 h.cz ut ez erz z0x0 z0x1 d0x1 d1x0 d2x0 d2x2 d2x3 d3x0)
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.q.ha h.b0 h.cz h.pay.floor ezr erz z0x0 z0x1 d0x1 d2x1)
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 5 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.cz un ue ezr erz az hz.hw z0x0 z0x1 d0x1 d1x0 d3x1)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x1 d1x0 d2x1)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d2x3)
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d2x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d3x0)
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d2x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 9 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d3x0 d4x1)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.b0 h.cz ut erz z0x0 z0x1 d0x1 d2x0 d2x3 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d4x0)
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d2x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 13 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d0x1 d2x3 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 14 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d0x1 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 15 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.q.ha h.b0 h.cz ut erz z0x0 z0x1 d0x1 d2x0 d2x3 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 16 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d0x1 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 17 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz ut erz z0x0 z0x1 d0x1 d2x0 d3x0 d4x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 18 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.ha h.b0 h.cz re ut erz z0x0 z0x1 d0x1 d2x0 d2x2 d2x3)
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d2x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 19 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ue erz z0x0 z0x1 d0x1 d2x0 d3x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 20 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz ut erz hz.hw z0x0 z0x1 d0x1 d2x0 d2x3 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 21 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz hz.hw z0x0 z0x1 d0x1 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 22 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz hz.hw z0x0 z0x1 d0x1 d2x0 d3x0)
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d2x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 19 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ue erz z0x0 z0x1 d0x1 d2x0 d3x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 23 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz ut erz hz.hw z0x0 z0x1 d0x1 d2x0 d2x3 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 21 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz hz.hw z0x0 z0x1 d0x1 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d3x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 24 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.q.ha h.b0 h.pay.pos h.pay.pole.1 h.pay.floor un ezr erz z0x0 z0x1 d0x1 d0x2)
  ·obtain ⟨d0x0,d0x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
   rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
   ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 25 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.cz h.pay.pos ut erz az z0x0 z0x1 d0x1 d1x0 d2x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d2x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 26 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.b0 h.cz re ut erz z0x0 z0x1 d0x1 d1x0 d2x0)
   ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d2x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 27 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.b0 h.cz h.pay.floor ur ezr erz z0x0 z0x1 d0x1 d2x1)
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 7 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut rb ez erz z0x0 z0x1 d0x0 d1x1)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d0x0 d1x0)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 28 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.cz h.pay.floor un ue ezr erz az hz.hw z0x0 z0x1 d1x1 d2x1)
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 8 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut uk ez kz kwz z0x0 z0x1 d0x2)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 9 ζ h.q.hc h.q.hL h.q.hi h.b0 h.pay.pos h.pay.pole.1 ut uk ez kz kwz z0x0 z0x1 d0x1 d0x2)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 10 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos ut uk ez kz kwz z0x1 d0x0 d0x1)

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
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk20 4 ζ h.q.hL h.q.hi h.q.hv.2 h.q.hK h.b0 h.cz h.pay.pos h.pay.pole.1 h.pay.floor uv av cm hg ie z0x1 d0x0 d1x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 29 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv cm hg ie z0x1 d0x0 d1x0 d1x2)
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk20 5 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk20 6 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x2)
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·obtain ⟨d1x0,d1x1,d1x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
    rcases hf with d2x0|d2x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 30 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv cm hg ie z0x0 z0x1 d1x2 d2x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk20 7 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d1x2 d2x0)
   ·rcases hf with d1x0|d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 3 d0x0 d2x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 31 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv ie z0x0 z0x1 d0x0 d1x0 d2x1 d3x2)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk16 0 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv ie z0x0 z0x1 d1x0 d2x0 d2x1 d3x2)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk16 1 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv ie z0x0 z0x1 d1x0 d2x0 d2x1 d3x2)
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 3 d0x0 d2x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk20 8 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk20 9 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d1x0 d2x0 d2x1 d3x2)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk20 10 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d1x0 d2x0 d2x1 d3x2)
  ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk16 2 ζ h.q.hi h.b0 h.cz h.pay.pos um ut cm hg ie ef gr her z0x0 z0x2 d0x1 d0x2)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk20 11 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 h.pay.floor uv av cm ie gr her hw z0x2 d0x0 d0x1)
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk20 12 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 h.pay.floor uv av cm ie gr her hw z0x0 z0x2 d0x1)
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk20 13 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 h.pay.floor uv av cm ie gr her hw z0x0 z0x1 d0x1)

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
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk23 20 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs hL wax1 d0x0 d2x0 d2x1)
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk20 14 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv hg ie hs hL wax0 wax1 d1x0 d2x1)
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk20 15 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv hg ie hs hL wax1 d0x0 d2x0 d2x1)
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk20 16 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hs hL wax1 d0x0 d2x0 d2x1)
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk23 21 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3)
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk20 17 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv hg ie hs wax0 wax1 wax3 d1x0 d2x3)
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk20 18 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv hg ie hs wax1 wax3 d0x0 d2x0 d2x3)
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk20 19 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hs wax1 wax3 d0x0 d2x0 d2x3)
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk23 22 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3)
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk23 22 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3)
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk23 23 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax3 d1x0 d2x3)
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk20 20 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hs wax1 wax3 d0x0 d2x0 d2x3)
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk23 24 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hs rv lmu2 g0x0 wax2 d0x0 d2x2)
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk23 24 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hs rv lmu2 g0x0 wax2 d0x0 d2x2)
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk23 24 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hs rv lmu g0x0 wax2 d1x0 d2x2)
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk16 3 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.b0 h.cz h.pay.pos h.pay.pole.1 uk ur hs rv g0x0 wax0 wax2 d2x2)
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk24 13 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hk hL lmu2 g0x0 y2 y d0x0 d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk24 14 ζ h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av uk ur cm hk lmu2 g0x0 y2 y d0x0 d1x0)
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk24 15 ζ h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av uk ur cm hk lmu g0x0 y2 y d0x0 d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk23 25 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ur cm ie hs rv lmu2 g0x0 y2 y d0x0 d1x0)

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
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 6 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 7 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk20 21 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie la hw high.eq wax0 wax1 wax2 d0x2)
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (14) with d1x0|d1x0
    ·rcases step53 r (28) with d2x0|d2x0
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 8 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0)
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk20 22 ζ h.q.hc h.q.hL h.q.hi h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 hg la high.eq wax0 wax1 d0x1 d1x0 d2x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq wax0 d1x0 d3x2)
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk16 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 d0x1 d1x0 d2x0)
     ·rcases step53 r (30) with d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 4 h.q.hv.1 h.b0 h.so hg ie high.eq wax0 d1x0 d2x2 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk16 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos uv g0x0 wax0 wax1 d0x1 d2x0 d2x1 d3x0)
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk20 23 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1 wax3 d0x3)
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (22) with d1x0|d1x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d1x0 d2x0)
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (11) with d4x0|d4x0
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk16 6 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax2 d0x2 d1x0 d2x0 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk16 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax2 d0x2 d2x0 d3x0 d4x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk20 24 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax2 d0x2 d2x0 d3x0 d3x1)
     ·rcases step53 k (21) with d3x0|d3x0
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk20 25 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg ie high.eq wax0 wax2 d0x2 d2x1 d2x2 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk20 26 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos uv hg high.eq wax0 wax2 d0x2 d2x0 d2x1 d2x2 d3x0)
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d2x0)
     ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk20 27 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos av hg high.eq high.w2 wax0 wax1 wax2 d0x2 d2x1 d3x0)
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases splitGap53 h.modT (by decide) (10) with d6x0|d6x0
         ·rcases step53 p (18) with d7x0|d7x0
          ·rcases step53 a (1) with d8x0|d8x0
           ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 0 h.q.he.1 h.q.hi un high.eq g0x0 wax0 d2x1 d3x0 d6x0 d7x0 d8x0)
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d9x0|d9x0
            ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 6 ay d8x0 d9x0)
            ·rcases step53 k (26) with d10x0|d10x0
             ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 0 h.q.hv.1 un ie lm high.eq high.w5 g0x0 wax0 d2x1 d6x0 d7x0 d10x0)
             ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk20 28 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz high.eq g0x0 wax0 wax1 wax2 d0x2 d2x1 d4x0 d5x0 d6x0 d7x0 d10x0)
          ·rcases step53 k (26) with d8x0|d8x0
           ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk20 29 ζ h.q.hc h.q.hv.1 h.b0 h.cz ie high.eq high.w5 g0x0 wax0 wax1 wax2 d0x2 d2x1 d3x0 d5x0 d6x0 d8x0)
           ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk20 30 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz high.eq g0x0 wax0 wax1 wax2 d0x2 d2x1 d3x0 d4x0 d5x0 d6x0 d8x0)
         ·rcases step53 k (26) with d7x0|d7x0
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk20 31 ζ h.q.hc h.q.hv.1 h.b0 h.cz h.pay.pos ie high.eq high.w5 g0x0 wax0 wax1 wax2 d0x2 d2x1 d3x0 d5x0 d7x0)
          ·rcases step53 T (46) with d8x0|d8x0
           ·rcases splitGap53 h.modT (by decide) (11) with d9x0|d9x0
            ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk21 0 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz high.eq g0x0 wax0 wax1 wax2 d0x2 d2x1 d3x0 d4x0 d5x0 d7x0 d9x0)
            ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 7 un d8x0 d9x0)
           ·rcases splitGap53 h.modT (by decide) (11) with d9x0|d9x0
            ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 8 d5x0 d8x0 d9x0)
            ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk21 1 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor high.eq g0x0 wax0 wax1 wax2 d0x2 d3x0 d4x0 d5x0 d7x0 d9x0)
        ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk21 2 ζ h.q.hc h.b0 h.cz h.pay.pos um ie lm high.eq g0x0 wax0 wax1 wax2 d0x2 d2x1 d4x0 d5x2 d6x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk21 3 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor um high.eq high.w5 g0x0 wax0 wax1 wax2 d0x2 d2x1 d4x0 d6x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d4x4)
    ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk21 4 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.cz ut high.w2 g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x2 d1x3 d2x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 p (79) with d4x0|d4x0
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk21 5 ζ h.q.hc h.b0 h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x3 d2x0 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk21 6 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d2x0 d3x0 d4x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk21 7 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x2 d1x3 d2x0 d3x0 d3x1 d3x5)
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk21 8 ζ h.q.hc h.q.hi h.q.ha h.b0 h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x3 d2x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 2 h.q.he.2 h.q.hi high.w2 d1x2 d2x0 d2x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk21 9 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x3)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk21 9 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x3)
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
     rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d2x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk21 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 y7 d0x1 d2x1)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk21 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz ut high.eq high.w2 g0x0 wax0 y7 d0x1 d1x0 d1x1 d1x3)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk21 12 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz ut ie lm high.w2 high.w5 g0x0 wax0 y7 d0x1 d1x0 d1x1 d1x3)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk21 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x1 d1x0 d1x1 d1x3)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk21 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x1 d1x0 d1x1 d1x3)
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk21 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax1 ge8 d1x1 d2x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk21 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk21 16 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz ut ie lm high.w2 high.w5 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk21 17 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk21 17 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk21 18 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av la high.eq g0x0 g0x1 y y2 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk21 19 ζ h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av la high.eq g0x0 g0x1 y y2 d0x0 d0x1)
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk21 20 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos av ie lm high.eq high.w2 g0x0 g0x1 y y2 d0x0 d2x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk21 21 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.cz ut lm high.eq high.w2 g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk21 22 ζ h.q.hL h.q.hi h.b0 h.cz h.pay.pos ut lm high.eq high.w2 g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk21 23 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk21 23 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk21 24 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av la high.eq g0x0 g0x1 y y2 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk21 25 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av lm high.w2 g0x0 g0x1 y y2 d0x0 d0x1)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk21 26 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor ut av ie lm high.eq high.w2 g0x0 g0x1 y y2 d0x0)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk21 27 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm high.eq high.w2 g0x1 y y2)
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
