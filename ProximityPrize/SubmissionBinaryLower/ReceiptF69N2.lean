import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCheck
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fz0:FQC.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1513345517 (.sub (.v 0) (.v 1))) (.mul 1249319094 (.v 1))) (.mul (-1713596999) (.v 2))) (.mul 339655786 (.v 3))) (.mul 1066780424 (.sub (.v 4) (.v 5)))) (.mul (-1406420210) (.v 6))) (.mul (-56830027) (.sub (.v 7) (.v 5)))) (.mul 340824955 (.v 8))) (.mul 28506355 (.v 9))) (.mul 42640484 (.v 10))) (.mul 331906247 (.v 11))) (.mul 54574457 (.v 12))) (.mul 18934720 (.v 13))) (.k 0)
private noncomputable def fz1:FQC.R:=.le (.k 0) (.v 8)
private noncomputable def fz2:FQC.R:=.le (.k 0) (.v 0)
private noncomputable def fz3:FQC.R:=.le (.v 1) (.v 0)
private noncomputable def fz4:FQC.R:=.le (.k 0) (.v 11)
private noncomputable def fz5:FQC.R:=.le (.k 0) (.v 9)
private noncomputable def fz6:FQC.R:=.le (.k 0) (.v 10)
private noncomputable def fz7:FQC.R:=.le (.k 0) (.v 5)
private noncomputable def fz8:FQC.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fz9:FQC.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fz10:FQC.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fz11:FQC.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fz12:FQC.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fz13:FQC.R:=.le (.k 0) (.v 12)
private noncomputable def fz14:FQC.R:=.le (.k 0) (.v 13)
private noncomputable def fz15:FQC.R:=.le (.k 0) (.v 6)
private noncomputable def fz16:FQC.R:=.le (.k 0) (.v 2)
private noncomputable def fz17:FQC.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fz18:FQC.R:=.le (.k 0) (.v 1)
private noncomputable def fz19:FQC.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fz20:FQC.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 14)
private noncomputable def fz21:FQC.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fz22:FQC.R:=.le (.k 512) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fz23:FQC.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fz24:FQC.R:=.le (.k 2) (.v 10)
private noncomputable def fz25:FQC.R:=.le (.v 10) (.k 0)
private noncomputable def fz26:FQC.R:=.le (.neg (.k 512)) (.v 12)
private noncomputable def fz27:FQC.R:=.le (.k 0) (.v 4)
private noncomputable def fz28:FQC.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 14)) (.v 6)) (.v 9)
private noncomputable def fz29:FQC.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fz30:FQC.R:=.le (.mul (-9) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def fz31:FQC.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 4 (.v 10))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 9)
private noncomputable def fz32:FQC.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 14))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fz33:FQC.R:=.le (.v 6) (.k 1)
private noncomputable def fz34:FQC.R:=.le (.v 14) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fz35:FQC.R:=.le (.v 3) (.sub (.v 14) (.mul 2 (.v 7)))
private noncomputable def fz36:FQC.R:=.le (.add (.sub (.v 14) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def fz37:FQC.R:=.le (.v 6) (.v 4)
private noncomputable def fz38:FQC.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fz39:FQC.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fz40:FQC.R:=.le (.v 14) (.k 1)
private noncomputable def fz41:FQC.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def fz42:FQC.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 7)))))
private noncomputable def fz43:FQC.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 14))
private noncomputable def fz44:FQC.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fz45:FQC.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 14)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 14)) (.mul 12 (.v 7))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fz46:FQC.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 14)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 14)) (.mul 20 (.v 7))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def fz47:FQC.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.v 14) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fz48:FQC.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def fz49:FQC.R:=.le (.v 6) (.k 0)
private noncomputable def fz50:FQC.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.add (.v 14) (.mul 3 (.sub (.k 1) (.v 6)))) (.v 6)) (.mul 4 (.v 7)))))
private noncomputable def fz51:FQC.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 7)))))
private noncomputable def fz52:FQC.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fz53:FQC.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 14)) (.mul 12 (.v 7))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fz54:FQC.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 14)) (.mul 20 (.v 7))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def fz55:FQC.R:=.le (.v 14) (.mul 2 (.v 4))
private noncomputable def fz56:FQC.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.add (.v 14) (.mul 3 (.sub (.k 1) (.v 6)))) (.v 6)) (.mul 4 (.v 7)))))
private noncomputable def fz57:FQC.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fz58:FQC.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 14)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fz59:FQC.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 14)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fz60:FQC.R:=.le (.v 5) (.k 1)
private noncomputable def fz61:FQC.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fz62:FQC.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fz63:FQC.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fz64:FQC.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 512))
private noncomputable def fz65:FQC.R:=.le (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def fz66:FQC.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1513345517 (.sub (.v 0) (.v 1))) (.mul 1249319094 (.v 1))) (.mul (-1713596999) (.v 2))) (.mul 339655786 (.v 3))) (.mul 1066780424 (.sub (.v 4) (.v 5)))) (.mul (-1406420210) (.v 6))) (.mul (-56830027) (.sub (.v 7) (.v 5)))) (.mul 340824955 (.v 8))) (.mul 2812845420 (.v 6))) (.mul 28506355 (.v 9))) (.mul 42640484 (.v 10))) (.mul (-786333421) (.v 15))) (.mul 331906247 (.v 11))) (.mul 54574457 (.v 12))) (.mul 18934720 (.v 13))) (.k 0)
private noncomputable def fz67:FQC.R:=.le (.k 0) (.v 14)
private noncomputable def fz68:FQC.R:=.le (.sub (.v 15) (.k 512)) (.v 8)
private noncomputable def fz69:FQC.R:=.le (.k 512) (.v 15)
private noncomputable def fz70:FQC.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fz71:FQC.R:=.le (.sub (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 512))) (.v 13)
private noncomputable def fz72:FQC.R:=.le (.sub (.mul 2 (.v 15)) (.v 0)) (.v 4)
private noncomputable def fz73:FQC.R:=.le (.add (.v 14) (.mul 2 (.v 15))) (.add (.v 3) (.mul 2 (.v 7)))
private noncomputable def fz74:FQC.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1513345517 (.sub (.v 0) (.v 1))) (.mul 1249319094 (.v 1))) (.mul (-1713596999) (.v 2))) (.mul 339655786 (.v 3))) (.mul 1066780424 (.sub (.v 4) (.v 5)))) (.mul (-1406420210) (.v 6))) (.mul (-56830027) (.sub (.v 7) (.v 5)))) (.mul 340824955 (.v 8))) (.mul 2812845420 (.v 6))) (.mul 28506355 (.v 9))) (.mul 42640484 (.v 10))) (.mul (-786333421) (.v 14))) (.mul 331906247 (.v 11))) (.mul 54574457 (.v 12))) (.mul 18934720 (.v 13))) (.k 0)
private noncomputable def fz75:FQC.R:=.le (.sub (.v 14) (.k 512)) (.v 8)
private noncomputable def fz76:FQC.R:=.le (.k 512) (.v 14)
private noncomputable def fz77:FQC.R:=.le (.sub (.add (.mul 2 (.v 14)) (.v 4)) (.v 0)) (.add (.mul 2 (.v 3)) (.mul 2 (.v 7)))
private noncomputable def fz78:FQC.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 14)
private noncomputable def fz79:FQC.R:=.le (.v 2) (.k 0)
private noncomputable def fz80:FQC.R:=.le (.v 14) (.v 4)
private noncomputable def fz81:FQC.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fz82:FQC.R:=.le (.mul (-15) (.k 512)) (.v 13)
private noncomputable def fz83:FQC.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fz84:FQC.R:=.le (.v 16) (.k 512)
private noncomputable def fz85:FQC.R:=.le (.mul (-10) (.k 512)) (.v 13)
private noncomputable def fz86:FQC.R:=.le (.mul 4 (.sub (.sub (.add (.v 14) (.mul 2 (.v 15))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def fz87:FQC.R:=.le (.v 15) (.k 512)
private noncomputable def fz88:FQC.R:=.le (.sub (.mul 4 (.v 14)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def fz89:FQC.R:=.le (.v 16) (.mul 2 (.k 512))
private noncomputable def fz90:FQC.R:=.le (.mul 2 (.k 512)) (.v 12)
private noncomputable def fz91:FQC.R:=.le (.mul (-2) (.k 512)) (.v 13)
private noncomputable def fz92:FQC.R:=.le (.v 15) (.mul 2 (.k 512))
private noncomputable def fz93:FQC.R:=.le (.v 16) (.mul 3 (.k 512))
private noncomputable def fz94:FQC.R:=.le (.mul 6 (.k 512)) (.v 13)
private noncomputable def fz95:FQC.R:=.le (.v 15) (.mul 3 (.k 512))
private noncomputable def fz96:FQC.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fz97:FQC.R:=.eq (.v 14) (.k 512)
private noncomputable def fz98:FQC.R:=.le (.mul 4 (.k 512)) (.v 12)
private noncomputable def fz99:FQC.R:=.le (.mul 30 (.k 512)) (.v 13)
private noncomputable def fz100:FQC.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fz101:FQC.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fz102:FQC.R:=.le (.sub (.v 16) (.k 512)) (.v 12)
private noncomputable def fz103:FQC.R:=.le (.mul 2 (.k 512)) (.v 15)
private noncomputable def fz104:FQC.R:=.le (.add (.mul (-6) (.k 512)) (.mul 5 (.v 16))) (.v 13)
private noncomputable def fz105:FQC.R:=.le (.sub (.v 15) (.k 512)) (.v 12)
private noncomputable def fz106:FQC.R:=.le (.mul 2 (.k 512)) (.v 14)
private noncomputable def fz107:FQC.R:=.le (.add (.mul (-6) (.k 512)) (.mul 5 (.v 15))) (.v 13)
private noncomputable def fz108:FQC.R:=.le (.v 15) (.sub (.mul 4 (.v 14)) (.k 512))
private noncomputable def fz109:FQC.R:=.le (.mul 4 (.v 14)) (.v 12)
private noncomputable def fz110:FQC.R:=.le (.mul 4 (.v 14)) (.v 15)
private noncomputable def fz111:FQC.R:=.eq (.v 8) (.v 14)
private noncomputable def fz112:FQC.R:=.eq (.v 14) (.mul 3 (.k 512))
private noncomputable def fz113:FQC.R:=.le (.mul 2 (.v 14)) (.mul 3 (.v 8))
private noncomputable def fz114:FQC.R:=.le (.mul 4 (.k 512)) (.v 8)
private noncomputable def fz115:FQC.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fz116:FQC.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 15)) (.v 14)) (.v 4))
private noncomputable def fz117:FQC.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 0 (.k 512))
private noncomputable def fz118:FQC.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 1 (.k 512))
private noncomputable def fz119:FQC.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 512))
private noncomputable def fz120:FQC.R:=.le (.mul 0 (.k 512)) (.v 13)
private noncomputable def fz121:FQC.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 512))
private noncomputable def fz122:FQC.R:=.le (.v 4) (.k 460)
private noncomputable def fz123:FQC.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 14)) (.v 0))
private noncomputable def fz124:FQC.R:=.le (.mul (-13) (.k 512)) (.v 13)
private noncomputable def fz125:FQC.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 230))
private noncomputable def fz126:FQC.R:=.le (.add (.k 460) (.k 1)) (.v 4)
private noncomputable def fz127:FQC.R:=.le (.mul 2 (.add (.k 230) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fz128:FQC.R:=.le (.v 5) (.k 0)
private noncomputable def fz129:FQC.R:=.le (.k 3) (.v 14)
private noncomputable def fz130:FQC.R:=.le (.v 4) (.k 462)
private noncomputable def fz131:FQC.R:=.le (.k 1) (.v 5)
private noncomputable def fz132:FQC.R:=.le (.add (.k 462) (.k 1)) (.v 4)
private noncomputable def fz133:FQC.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 512))
private noncomputable def fz134:FQC.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 512))
private noncomputable def fz135:FQC.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 178))
private noncomputable def fz136:FQC.R:=.le (.v 4) (.k 358)
private noncomputable def fz137:FQC.R:=.le (.mul 2 (.add (.k 178) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fz138:FQC.R:=.eq (.v 15) (.k 512)
private noncomputable def fz139:FQC.R:=.le (.mul (-3) (.k 512)) (.v 13)
private noncomputable def fz140:FQC.R:=.le (.add (.k 358) (.k 1)) (.v 4)
private noncomputable def fz141:FQC.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 179))
private noncomputable def fz142:FQC.R:=.eq (.v 14) (.k 1)
private noncomputable def fz143:FQC.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fz144:FQC.R:=.le (.mul 2 (.add (.k 179) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fz145:FQC.R:=.le (.v 7) (.k 666)
private noncomputable def fz146:FQC.R:=.le (.add (.k 666) (.k 1)) (.v 7)
private noncomputable def fz147:FQC.R:=.le (.v 3) (.k 333)
private noncomputable def fz148:FQC.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fz149:FQC.R:=.le (.add (.k 333) (.k 1)) (.v 3)
private noncomputable def fz150:FQC.R:=.le (.v 4) (.k 360)
private noncomputable def fz151:FQC.R:=.le (.add (.k 360) (.k 1)) (.v 4)
private noncomputable def fz152:FQC.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15)))) (.add (.mul 3 (.sub (.v 14) (.v 0))) (.v 6))
private noncomputable def fz153:FQC.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fz154:FQC.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 512))
private noncomputable def fz155:FQC.R:=.le (.mul (-12) (.k 512)) (.v 13)
private noncomputable def fz156:FQC.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 170))
private noncomputable def fz157:FQC.R:=.le (.mul 2 (.add (.k 170) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fz158:FQC.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 170))
private noncomputable def fz159:FQC.R:=.le (.v 9) (.k 658)
private noncomputable def fz160:FQC.R:=.le (.add (.k 1) (.k 1)) (.v 14)
private noncomputable def fz161:FQC.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 15)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fz162:FQC.R:=.le (.v 3) (.k 426)
private noncomputable def fz163:FQC.R:=.le (.add (.k 426) (.k 1)) (.v 3)
private noncomputable def fz164:FQC.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 171))
private noncomputable def fz165:FQC.R:=.le (.v 10) (.k 686)
private noncomputable def fz166:FQC.R:=.le (.mul 4 (.add (.k 171) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fz167:FQC.R:=.le (.add (.k 686) (.k 1)) (.v 10)
private noncomputable def fz168:FQC.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 171))
private noncomputable def fz169:FQC.R:=.le (.mul 2 (.add (.k 171) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fz170:FQC.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14)))) (.mul 2 (.v 9))
private noncomputable def fz171:FQC.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 14))
private noncomputable def fz172:FQC.R:=.le (.v 9) (.k 1679)
private noncomputable def fz173:FQC.R:=.le (.add (.k 1679) (.k 1)) (.v 9)
private noncomputable def fz174:FQC.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fz175:FQC.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fz176:FQC.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fz177:FQC.R:=.eq (.v 2) (.k 1)
private noncomputable def fz178:FQC.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14)) (.k 0)
private noncomputable def fz179:FQC.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fz180:FQC.R:=.le (.mul 7 (.k 512)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fz181:FQC.R:=.le (.mul (-9) (.k 512)) (.v 13)
private noncomputable def fz182:FQC.R:=.le (.mul 8 (.k 512)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fz183:FQC.R:=.eq (.v 15) (.mul 2 (.k 512))
private noncomputable def fz184:FQC.R:=.eq (.v 8) (.v 15)
private noncomputable def fz185:FQC.R:=.le (.mul (-6) (.k 512)) (.v 13)
private noncomputable def fz186:FQC.R:=.eq (.v 15) (.mul 3 (.k 512))
private noncomputable def fz187:FQC.R:=.le (.mul 2 (.v 15)) (.mul 3 (.v 8))
private noncomputable def fz188:FQC.R:=.le (.mul 4 (.k 512)) (.v 15)
@[reducible] private noncomputable def fzc0:List FQC.C:=[⟨[fz0,fz1,fz2,fz3,fz4,fz5,fz6,fz7,fz8,fz9,fz10,fz11,fz12,fz13,fz14],[2,681649910,606391141,528052846,663812494,57012710,85280968,920625373,1099275421,920625373,792939626,32000,(-679279572),109148914,37869440]⟩,⟨[fz0,fz24,fz25],[0,1,1]⟩,⟨[fz0,fz24,fz25],[0,1,1]⟩,⟨[fz0,fz25,fz24],[0,1,1]⟩,⟨[fz0,fz25,fz24],[0,1,1]⟩,⟨[fz0,fz25,fz24],[0,1,1]⟩,⟨[fz0,fz25,fz24],[0,1,1]⟩,⟨[fz0,fz25,fz24],[0,1,1]⟩,⟨[fz0,fz25,fz24],[0,1,1]⟩,⟨[fz0,fz25,fz24],[0,1,1]⟩,⟨[fz0,fz25,fz24],[0,1,1]⟩,⟨[fz0,fz25,fz24],[0,1,1]⟩,⟨[fz0,fz25,fz24],[0,1,1]⟩,⟨[fz0,fz25,fz24],[0,1,1]⟩,⟨[fz0,fz25,fz24],[0,1,1]⟩,⟨[fz0,fz25,fz24],[0,1,1]⟩,⟨[fz0,fz25,fz24],[0,1,1]⟩,⟨[fz0,fz25,fz24],[0,1,1]⟩,⟨[fz0,fz25,fz24],[0,1,1]⟩,⟨[fz0,fz25,fz24],[0,1,1]⟩,⟨[fz0,fz25,fz24],[0,1,1]⟩,⟨[fz0,fz1,fz26,fz2,fz3,fz4,fz5,fz60,fz38,fz61,fz62,fz29,fz63,fz64,fz65],[1,340824955,54574457,1249303094,264026423,331906247,28506355,221006827,42640484,307176789,396485813,1406420210,1009950397,58413186,18934720]⟩]
private theorem fzk0:FQC.allOk 14 fzc0=true:=by decide +kernel
@[reducible] private noncomputable def fzc1:List FQC.C:=[⟨[fz0,fz15,fz16,fz17,fz18,fz19,fz20,fz21,fz22,fz23],[0,1,51,43,2,2,1,4,1,1]⟩,⟨[fz0,fz1,fz26,fz15,fz16,fz27,fz3,fz4,fz28,fz29,fz9,fz10,fz20,fz22,fz30,fz31],[2,681649910,109148914,533663317,2896273654,831964251,528052846,663812494,35692468,84952466,903349187,2215908406,142293678,113590289,37869440,21320242]⟩,⟨[fz0,fz1,fz26,fz16,fz27,fz3,fz4,fz29,fz9,fz10,fz20,fz21,fz22,fz30,fz32,fz31],[6,2044949730,327446742,4487451956,1639273521,1584158538,1991437482,1111476630,2710047561,4118731099,855190650,2528994119,483540739,113608320,35692468,63960726]⟩,⟨[fz0,fz1,fz26,fz33,fz16,fz3,fz4,fz34,fz6,fz7,fz29,fz9,fz22,fz30,fz32,fz35],[12,4089899460,654893484,2106764668,2335628928,3168317076,3982874964,9888973656,511685808,5277879564,5501508588,8698642164,3014110537,227216640,114025420,11599354956]⟩,⟨[fz0,fz36,fz35],[0,1,1]⟩,⟨[fz0,fz1,fz26,fz16,fz27,fz3,fz4,fz37,fz38,fz29,fz10,fz22,fz30,fz25,fz39,fz40],[2,681649910,109148914,1071112202,1344545423,528052846,663812494,105228271,1009950397,61727448,2503352926,114066483,37869440,924669429,28506355,285063550]⟩,⟨[fz0,fz1,fz26,fz15,fz16,fz17,fz27,fz3,fz4,fz34,fz38,fz10,fz22,fz30,fz25,fz41],[2,681649910,109148914,1115830256,1356175752,346790998,879646594,528052846,663812494,285063550,1009950397,2503352926,114066483,37869440,924669429,28506355]⟩,⟨[fz0,fz1,fz26,fz16,fz17,fz3,fz4,fz34,fz6,fz7,fz9,fz10,fz21,fz22,fz30,fz42],[2,681649910,109148914,834896540,346790998,528052846,663812494,285063550,85280968,879646594,1449773694,507876076,855222650,114066483,37869440,28506355]⟩,⟨[fz0,fz1,fz26,fz15,fz17,fz3,fz4,fz6,fz7,fz9,fz10,fz21,fz22,fz30,fz43,fz44],[2,681649910,109148914,152678830,346790998,528052846,663812494,85280968,24455944,1022178369,518023131,1130139145,114066483,37869440,427595325,28506355]⟩,⟨[fz0,fz1,fz26,fz16,fz17,fz3,fz4,fz34,fz6,fz7,fz9,fz10,fz21,fz22,fz30,fz45],[12,4089899460,654893484,3869125040,2080745988,3168317076,3982874964,1140254200,511685808,5277879564,8698642164,2477129356,5701463000,684398898,227216640,28506355]⟩,⟨[fz0,fz1,fz26,fz16,fz17,fz3,fz4,fz34,fz6,fz7,fz9,fz10,fz21,fz22,fz30,fz46],[24,8179798920,1309786968,7738250080,4161491976,6336634152,7965749928,1140254200,1023371616,10555759128,17397284328,4954258712,13683434400,1368797796,454433280,28506355]⟩,⟨[fz0,fz36,fz35],[0,1,1]⟩,⟨[fz0,fz36,fz35],[0,1,1]⟩,⟨[fz0,fz36,fz35],[0,1,1]⟩,⟨[fz0,fz1,fz26,fz15,fz27,fz3,fz4,fz38,fz10,fz21,fz22,fz30,fz25,fz47,fz48,fz40],[10,3408249550,545744570,2631313190,7866142950,2640264230,3319062470,5049751985,9916143435,1983346715,570332415,189347200,4623347145,7715931,134815844,1579636370]⟩,⟨[fz0,fz1,fz26,fz15,fz17,fz27,fz3,fz4,fz34,fz38,fz10,fz21,fz22,fz30,fz25,fz41],[2,681649910,109148914,437742380,346790998,879646594,528052846,663812494,285063550,1009950397,1825265050,678087876,114066483,37869440,924669429,28506355]⟩,⟨[fz0,fz1,fz26,fz27,fz3,fz4,fz34,fz6,fz7,fz9,fz10,fz22,fz30,fz49,fz50,fz42],[20,6816499100,1091489140,7524844230,5280528460,6638124940,6318545480,852809680,682597440,10440802690,6695167300,1140664830,378694400,2440527710,173395499,111668051]⟩,⟨[fz0,fz1,fz26,fz17,fz27,fz3,fz4,fz38,fz9,fz10,fz22,fz30,fz25,fz47,fz49,fz44],[4,1363299820,218297828,123454896,2830405390,1056105692,1327624988,1380631696,639269098,2726197452,228132966,75738880,1210069760,28506355,692364765,28506355]⟩,⟨[fz0,fz1,fz26,fz17,fz27,fz3,fz4,fz34,fz38,fz9,fz10,fz22,fz30,fz25,fz49,fz45],[12,4089899460,654893484,2080745988,7636025520,3168317076,3982874964,1140254200,4997085738,1062616644,8178592356,684398898,227216640,4485399930,1934562520,28506355]⟩,⟨[fz0,fz1,fz26,fz16,fz17,fz27,fz3,fz4,fz34,fz38,fz10,fz22,fz30,fz25,fz49,fz46],[24,8179798920,1309786968,310550224,4161491976,17397284328,6336634152,7965749928,1140254200,12119404764,18637693112,1368797796,454433280,11096033148,3713849928,28506355]⟩,⟨[fz0,fz36,fz35],[0,1,1]⟩,⟨[fz0,fz1,fz26,fz27,fz3,fz4,fz38,fz9,fz10,fz22,fz30,fz25,fz47,fz49,fz51,fz40],[10,3408249550,545744570,8501331225,2640264230,3319062470,2988623380,2061128605,6506856390,570332415,189347200,2562218540,7715931,1413162130,134815844,1579636370]⟩,⟨[fz0,fz1,fz26,fz15,fz17,fz27,fz3,fz4,fz34,fz38,fz10,fz21,fz22,fz30,fz25,fz41],[2,681649910,109148914,437742380,346790998,879646594,528052846,663812494,285063550,1009950397,1825265050,678087876,114066483,37869440,924669429,28506355]⟩,⟨[fz0,fz1,fz26,fz17,fz27,fz3,fz4,fz34,fz38,fz9,fz10,fz22,fz30,fz25,fz49,fz42],[2,681649910,109148914,346790998,1272670920,528052846,663812494,285063550,832847623,177102774,1363098726,114066483,37869440,747566655,417448270,28506355]⟩,⟨[fz0,fz1,fz26,fz17,fz27,fz3,fz4,fz38,fz9,fz10,fz22,fz30,fz25,fz47,fz49,fz44],[4,1363299820,218297828,123454896,2830405390,1056105692,1327624988,1380631696,639269098,2726197452,228132966,75738880,1210069760,28506355,692364765,28506355]⟩,⟨[fz0,fz1,fz26,fz17,fz27,fz3,fz4,fz34,fz38,fz9,fz10,fz22,fz30,fz25,fz49,fz45],[12,4089899460,654893484,2080745988,7636025520,3168317076,3982874964,1140254200,4997085738,1062616644,8178592356,684398898,227216640,4485399930,1934562520,28506355]⟩,⟨[fz0,fz1,fz26,fz17,fz27,fz3,fz4,fz34,fz38,fz10,fz21,fz22,fz30,fz25,fz49,fz46],[24,8179798920,1309786968,4161491976,17397284328,6336634152,7965749928,1140254200,12119404764,18482418000,155275112,1368797796,454433280,11096033148,3869125040,28506355]⟩,⟨[fz0,fz1,fz26,fz17,fz27,fz3,fz4,fz38,fz9,fz10,fz22,fz30,fz25,fz47,fz49,fz52],[4,1363299820,218297828,123454896,2830405390,1056105692,1327624988,1380631696,639269098,2726197452,228132966,75738880,1210069760,28506355,692364765,28506355]⟩,⟨[fz0,fz36,fz35],[0,1,1]⟩,⟨[fz0,fz1,fz26,fz27,fz3,fz4,fz38,fz9,fz10,fz22,fz30,fz25,fz47,fz49,fz53,fz40],[130,44307244150,7094679410,102428355285,34323434990,43147812110,33459470180,32187305625,79196499310,7414321395,2461513600,27916207260,235122947,16348870030,269631688,17838955930]⟩,⟨[fz0,fz1,fz26,fz15,fz17,fz27,fz3,fz4,fz34,fz38,fz10,fz21,fz22,fz30,fz25,fz41],[2,681649910,109148914,437742380,346790998,879646594,528052846,663812494,285063550,1009950397,1825265050,678087876,114066483,37869440,924669429,28506355]⟩,⟨[fz0,fz1,fz26,fz17,fz27,fz3,fz4,fz34,fz38,fz9,fz10,fz22,fz30,fz25,fz49,fz42],[2,681649910,109148914,346790998,1272670920,528052846,663812494,285063550,832847623,177102774,1363098726,114066483,37869440,747566655,417448270,28506355]⟩]
private theorem fzk1:FQC.allOk 15 fzc1=true:=by decide +kernel
@[reducible] private noncomputable def fzc2:List FQC.C:=[⟨[fz0,fz1,fz26,fz17,fz27,fz3,fz4,fz38,fz9,fz10,fz22,fz30,fz25,fz47,fz49,fz44],[4,1363299820,218297828,123454896,2830405390,1056105692,1327624988,1380631696,639269098,2726197452,228132966,75738880,1210069760,28506355,692364765,28506355]⟩,⟨[fz0,fz1,fz26,fz17,fz27,fz3,fz4,fz34,fz38,fz9,fz10,fz22,fz30,fz25,fz49,fz45],[12,4089899460,654893484,2080745988,7636025520,3168317076,3982874964,1140254200,4997085738,1062616644,8178592356,684398898,227216640,4485399930,1934562520,28506355]⟩,⟨[fz0,fz1,fz26,fz17,fz27,fz3,fz4,fz34,fz38,fz10,fz21,fz22,fz30,fz25,fz49,fz46],[24,8179798920,1309786968,4161491976,17397284328,6336634152,7965749928,1140254200,12119404764,18482418000,155275112,1368797796,454433280,11096033148,3869125040,28506355]⟩,⟨[fz0,fz36,fz35],[0,1,1]⟩,⟨[fz0,fz1,fz26,fz27,fz3,fz4,fz38,fz9,fz10,fz22,fz30,fz25,fz47,fz49,fz54,fz40],[70,23857746850,3820211990,56813001695,18481849610,23233437290,20920363660,14427900235,45547994730,3992326905,1325430400,17935529780,188827361,10566214130,67407922,8361137710]⟩,⟨[fz0,fz1,fz26,fz15,fz16,fz17,fz27,fz3,fz4,fz34,fz38,fz10,fz22,fz30,fz25,fz41],[2,681649910,109148914,1115830256,1356175752,346790998,879646594,528052846,663812494,285063550,1009950397,2503352926,114066483,37869440,924669429,28506355]⟩,⟨[fz0,fz1,fz26,fz17,fz27,fz3,fz4,fz34,fz38,fz9,fz10,fz22,fz30,fz25,fz49,fz42],[2,681649910,109148914,346790998,1272670920,528052846,663812494,285063550,832847623,177102774,1363098726,114066483,37869440,747566655,417448270,28506355]⟩,⟨[fz0,fz1,fz26,fz17,fz27,fz3,fz4,fz38,fz9,fz10,fz22,fz30,fz25,fz47,fz49,fz44],[4,1363299820,218297828,123454896,2830405390,1056105692,1327624988,1380631696,639269098,2726197452,228132966,75738880,1210069760,28506355,692364765,28506355]⟩,⟨[fz0,fz1,fz26,fz17,fz27,fz3,fz4,fz34,fz38,fz9,fz10,fz22,fz30,fz25,fz49,fz45],[12,4089899460,654893484,2080745988,7636025520,3168317076,3982874964,1140254200,4997085738,1062616644,8178592356,684398898,227216640,4485399930,1934562520,28506355]⟩,⟨[fz0,fz1,fz26,fz16,fz17,fz27,fz3,fz4,fz34,fz38,fz10,fz22,fz30,fz25,fz49,fz46],[24,8179798920,1309786968,310550224,4161491976,17397284328,6336634152,7965749928,1140254200,12119404764,18637693112,1368797796,454433280,11096033148,3713849928,28506355]⟩,⟨[fz0,fz36,fz35],[0,1,1]⟩,⟨[fz0,fz1,fz26,fz15,fz2,fz27,fz3,fz4,fz38,fz10,fz22,fz30,fz25,fz47,fz55,fz48],[20,6816499100,1091489140,2145938685,2266681960,11680422380,5280528460,6638124940,10099503970,19265616380,1140664830,378694400,9246694290,72098911,4292613720,212964639]⟩,⟨[fz0,fz1,fz26,fz16,fz3,fz4,fz6,fz7,fz9,fz10,fz21,fz22,fz30,fz55,fz56,fz51],[10,3408249550,545744570,2440527710,2640264230,3319062470,426404840,4706870210,7403187090,2385061760,4121794630,570332415,189347200,1579636370,7715931,134815844]⟩,⟨[fz0,fz1,fz26,fz16,fz3,fz4,fz6,fz7,fz9,fz10,fz21,fz22,fz30,fz47,fz55,fz52],[10,3408249550,545744570,3500403480,2640264230,3319062470,426404840,7403187090,8751345530,1566841205,4940015185,570332415,189347200,75123853,231477930,67407922]⟩,⟨[fz0,fz1,fz26,fz16,fz3,fz4,fz6,fz7,fz9,fz10,fz21,fz22,fz30,fz47,fz55,fz53],[130,44307244150,7094679410,32697740060,34323434990,43147812110,5543262920,66581946490,98937749050,28794925915,50401573395,7414321395,2461513600,235122947,17838955930,269631688]⟩,⟨[fz0,fz1,fz26,fz16,fz3,fz4,fz6,fz7,fz9,fz10,fz21,fz22,fz30,fz43,fz55,fz54],[24,8179798920,1309786968,3576758104,6336634152,7965749928,1023371616,7534521352,15886665440,6464877600,9151577736,1368797796,454433280,1510618888,4161491976,28506355]⟩,⟨[fz0,fz1,fz26,fz16,fz27,fz3,fz4,fz37,fz38,fz29,fz10,fz22,fz30,fz25,fz43,fz57],[2,681649910,109148914,215921552,346822998,528052846,663812494,675355371,1009950397,346790998,1648162276,114066483,37869440,924669429,427595325,28506355]⟩,⟨[fz0,fz36,fz35],[0,1,1]⟩,⟨[fz0,fz36,fz35],[0,1,1]⟩,⟨[fz0,fz1,fz26,fz15,fz16,fz27,fz3,fz4,fz38,fz10,fz22,fz30,fz25,fz58,fz48,fz40],[20,6816499100,1091489140,9885173945,8396342720,15732285900,5280528460,6638124940,10099503970,24107617540,1140664830,378694400,9246694290,7715931,277347619,3390750670]⟩,⟨[fz0,fz1,fz26,fz15,fz3,fz4,fz34,fz38,fz29,fz9,fz10,fz21,fz22,fz30,fz25,fz41],[2,681649910,109148914,784533378,528052846,663812494,285063550,130303803,346790998,879646594,945618456,1557734470,114066483,37869440,45022835,28506355]⟩,⟨[fz0,fz1,fz26,fz15,fz16,fz3,fz4,fz34,fz6,fz7,fz29,fz9,fz10,fz22,fz30,fz42],[2,681649910,109148914,1202013648,2545341840,528052846,663812494,285063550,85280968,879646594,346790998,1449773694,1363098726,114066483,37869440,28506355]⟩,⟨[fz0,fz1,fz26,fz15,fz3,fz4,fz6,fz7,fz29,fz9,fz10,fz21,fz22,fz30,fz58,fz44],[22,7498149010,1200638054,1218214858,5808581306,7301937434,938090648,9676112534,2959510328,15947510634,1422301191,15852293195,1254731313,416563840,85519065,228050840]⟩,⟨[fz0,fz1,fz26,fz15,fz16,fz3,fz4,fz34,fz6,fz7,fz29,fz9,fz10,fz22,fz30,fz45],[12,4089899460,654893484,7782208988,15272051040,3168317076,3982874964,1140254200,511685808,5277879564,2080745988,8698642164,8178592356,684398898,227216640,28506355]⟩,⟨[fz0,fz1,fz26,fz15,fz3,fz4,fz34,fz6,fz7,fz29,fz9,fz10,fz21,fz22,fz30,fz46],[24,8179798920,1309786968,292366936,6336634152,7965749928,1140254200,1023371616,10555759128,4161491976,17397284328,1085133672,17552559440,1368797796,454433280,28506355]⟩,⟨[fz0,fz36,fz35],[0,1,1]⟩,⟨[fz0,fz1,fz26,fz16,fz27,fz3,fz4,fz38,fz9,fz10,fz22,fz30,fz25,fz56,fz51,fz40],[10,3408249550,545744570,2440527710,7281067370,2640264230,3319062470,1768359525,3281392460,6506856390,570332415,189347200,1341954685,7715931,134815844,1579636370]⟩,⟨[fz0,fz1,fz26,fz15,fz16,fz3,fz4,fz34,fz38,fz29,fz9,fz10,fz22,fz30,fz25,fz41],[2,681649910,109148914,2342267848,3115468940,528052846,663812494,285063550,130303803,346790998,879646594,2503352926,114066483,37869440,45022835,28506355]⟩,⟨[fz0,fz1,fz26,fz16,fz27,fz3,fz4,fz34,fz38,fz29,fz9,fz10,fz22,fz30,fz25,fz42],[2,681649910,109148914,141314544,1202013648,528052846,663812494,285063550,762190351,346790998,247760046,1363098726,114066483,37869440,676909383,28506355]⟩,⟨[fz0,fz1,fz26,fz17,fz27,fz3,fz4,fz38,fz29,fz9,fz10,fz22,fz30,fz25,fz58,fz44],[22,7498149010,1200638054,1218214858,15852293195,5808581306,7301937434,11014236928,1741295470,95217439,17274594386,1254731313,416563840,10076146280,85519065,228050840]⟩,⟨[fz0,fz1,fz26,fz16,fz17,fz27,fz3,fz4,fz34,fz38,fz9,fz10,fz22,fz30,fz25,fz45],[12,4089899460,654893484,3869125040,2080745988,5701463000,3168317076,3982874964,1140254200,3062523218,2997179164,8178592356,684398898,227216640,2550837410,28506355]⟩,⟨[fz0,fz1,fz26,fz16,fz17,fz27,fz3,fz4,fz34,fz38,fz29,fz10,fz22,fz30,fz25,fz46],[24,8179798920,1309786968,310550224,447642048,17397284328,6336634152,7965749928,1140254200,12119404764,3713849928,18637693112,1368797796,454433280,11096033148,28506355]⟩]
private theorem fzk2:FQC.allOk 15 fzc2=true:=by decide +kernel
@[reducible] private noncomputable def fzc3:List FQC.C:=[⟨[fz0,fz1,fz26,fz17,fz27,fz3,fz4,fz38,fz29,fz9,fz10,fz22,fz30,fz25,fz58,fz52],[22,7498149010,1200638054,1218214858,15852293195,5808581306,7301937434,11014236928,1741295470,95217439,17274594386,1254731313,416563840,10076146280,85519065,228050840]⟩,⟨[fz0,fz36,fz35],[0,1,1]⟩,⟨[fz0,fz1,fz26,fz16,fz27,fz3,fz4,fz38,fz9,fz10,fz22,fz30,fz25,fz58,fz53,fz40],[250,85206238750,13643614250,50581530580,175304117135,66006605750,82976561750,38330914450,87912885175,151577504990,14258310375,4733680000,27670793450,235122947,554695238,40997645280]⟩,⟨[fz0,fz1,fz26,fz15,fz16,fz3,fz4,fz34,fz38,fz29,fz9,fz10,fz22,fz30,fz25,fz41],[2,681649910,109148914,2342267848,3115468940,528052846,663812494,285063550,130303803,346790998,879646594,2503352926,114066483,37869440,45022835,28506355]⟩,⟨[fz0,fz1,fz26,fz16,fz17,fz27,fz3,fz4,fz34,fz38,fz9,fz10,fz22,fz30,fz25,fz42],[2,681649910,109148914,834896540,346790998,855222650,528052846,663812494,285063550,415399353,594551044,1363098726,114066483,37869440,330118385,28506355]⟩,⟨[fz0,fz1,fz26,fz17,fz27,fz3,fz4,fz38,fz29,fz9,fz10,fz22,fz30,fz25,fz58,fz44],[22,7498149010,1200638054,1218214858,15852293195,5808581306,7301937434,11014236928,1741295470,95217439,17274594386,1254731313,416563840,10076146280,85519065,228050840]⟩,⟨[fz0,fz1,fz26,fz16,fz17,fz27,fz3,fz4,fz34,fz38,fz9,fz10,fz22,fz30,fz25,fz45],[12,4089899460,654893484,3869125040,2080745988,5701463000,3168317076,3982874964,1140254200,3062523218,2997179164,8178592356,684398898,227216640,2550837410,28506355]⟩,⟨[fz0,fz1,fz26,fz16,fz17,fz27,fz3,fz4,fz34,fz38,fz29,fz10,fz22,fz30,fz25,fz46],[24,8179798920,1309786968,310550224,447642048,17397284328,6336634152,7965749928,1140254200,12119404764,3713849928,18637693112,1368797796,454433280,11096033148,28506355]⟩,⟨[fz0,fz36,fz35],[0,1,1]⟩,⟨[fz0,fz1,fz26,fz16,fz27,fz3,fz4,fz38,fz9,fz10,fz22,fz30,fz25,fz58,fz54,fz40],[260,88614488300,14189358820,60148647040,187419478010,68646869980,86295624220,47629884360,83663667250,169178266140,14828642790,4923027200,36543358520,377654722,277347619,41306282520]⟩,⟨[fz0,fz1,fz26,fz15,fz3,fz4,fz34,fz38,fz29,fz9,fz10,fz21,fz22,fz30,fz25,fz41],[2,681649910,109148914,784533378,528052846,663812494,285063550,130303803,346790998,879646594,945618456,1557734470,114066483,37869440,45022835,28506355]⟩,⟨[fz0,fz1,fz26,fz27,fz3,fz4,fz34,fz37,fz38,fz29,fz9,fz10,fz22,fz30,fz25,fz42],[2,681649910,109148914,1202013648,528052846,663812494,285063550,70657272,832847623,346790998,177102774,1363098726,114066483,37869440,747566655,28506355]⟩,⟨[fz0,fz1,fz26,fz17,fz27,fz3,fz4,fz38,fz29,fz9,fz10,fz22,fz30,fz25,fz58,fz44],[22,7498149010,1200638054,1218214858,15852293195,5808581306,7301937434,11014236928,1741295470,95217439,17274594386,1254731313,416563840,10076146280,85519065,228050840]⟩,⟨[fz0,fz1,fz26,fz17,fz27,fz3,fz4,fz34,fz38,fz29,fz9,fz10,fz22,fz30,fz25,fz45],[12,4089899460,654893484,146183468,7636025520,3168317076,3982874964,1140254200,4997085738,1934562520,1062616644,8178592356,684398898,227216640,4485399930,28506355]⟩,⟨[fz0,fz1,fz26,fz16,fz17,fz27,fz3,fz4,fz34,fz38,fz29,fz10,fz22,fz30,fz25,fz46],[24,8179798920,1309786968,310550224,447642048,17397284328,6336634152,7965749928,1140254200,12119404764,3713849928,18637693112,1368797796,454433280,11096033148,28506355]⟩,⟨[fz0,fz36,fz35],[0,1,1]⟩,⟨[fz0,fz36,fz35],[0,1,1]⟩,⟨[fz0,fz1,fz26,fz15,fz16,fz27,fz3,fz4,fz38,fz10,fz22,fz30,fz25,fz59,fz48,fz40],[10,3408249550,545744570,4833277950,4121012050,7969022030,2640264230,3319062470,5049751985,12002369230,570332415,189347200,4623347145,5143954,137387821,1733954990]⟩,⟨[fz0,fz1,fz26,fz15,fz3,fz4,fz34,fz38,fz29,fz9,fz10,fz21,fz22,fz30,fz25,fz41],[2,681649910,109148914,784533378,528052846,663812494,285063550,130303803,346790998,879646594,945618456,1557734470,114066483,37869440,45022835,28506355]⟩,⟨[fz0,fz1,fz26,fz16,fz27,fz3,fz4,fz34,fz6,fz7,fz9,fz10,fz22,fz30,fz50,fz42],[20,6816499100,1091489140,4881055420,5084316520,5280528460,6638124940,6318545480,852809680,5563652860,12881330400,6695167300,1140664830,378694400,173395499,111668051]⟩,⟨[fz0,fz1,fz26,fz15,fz16,fz27,fz3,fz4,fz38,fz29,fz10,fz22,fz30,fz25,fz59,fz44],[4,1363299820,218297828,445189623,431843104,2899547388,1056105692,1327624988,2019900794,693581996,3296324552,228132966,75738880,1849338858,17103813,39908897]⟩,⟨[fz0,fz1,fz26,fz15,fz3,fz4,fz34,fz6,fz7,fz29,fz9,fz10,fz21,fz22,fz30,fz45],[12,4089899460,654893484,146183468,3168317076,3982874964,1140254200,511685808,5277879564,2080745988,8698642164,542566836,7636025520,684398898,227216640,28506355]⟩,⟨[fz0,fz1,fz26,fz15,fz3,fz4,fz34,fz6,fz7,fz29,fz9,fz10,fz21,fz22,fz30,fz46],[24,8179798920,1309786968,292366936,6336634152,7965749928,1140254200,1023371616,10555759128,4161491976,17397284328,1085133672,17552559440,1368797796,454433280,28506355]⟩,⟨[fz0,fz36,fz35],[0,1,1]⟩,⟨[fz0,fz1,fz26,fz16,fz27,fz3,fz4,fz38,fz9,fz10,fz22,fz30,fz25,fz59,fz51,fz40],[10,3408249550,545744570,2697725410,7306787140,2640264230,3319062470,1639760675,3409991310,6506856390,570332415,189347200,1213355835,5143954,137387821,1733954990]⟩,⟨[fz0,fz1,fz26,fz15,fz16,fz27,fz3,fz4,fz34,fz38,fz29,fz10,fz22,fz30,fz25,fz41],[2,681649910,109148914,1462621254,1356175752,879646594,528052846,663812494,285063550,1009950397,346790998,2503352926,114066483,37869440,924669429,28506355]⟩,⟨[fz0,fz1,fz26,fz16,fz17,fz27,fz3,fz4,fz34,fz38,fz9,fz10,fz22,fz30,fz25,fz42],[2,681649910,109148914,834896540,346790998,855222650,528052846,663812494,285063550,415399353,594551044,1363098726,114066483,37869440,330118385,28506355]⟩,⟨[fz0,fz1,fz26,fz16,fz17,fz27,fz3,fz4,fz38,fz29,fz10,fz22,fz30,fz25,fz59,fz44],[4,1363299820,218297828,431843104,445189623,2899547388,1056105692,1327624988,2019900794,248392373,3296324552,228132966,75738880,1849338858,17103813,39908897]⟩,⟨[fz0,fz1,fz26,fz16,fz17,fz27,fz3,fz4,fz34,fz38,fz9,fz10,fz22,fz30,fz25,fz45],[12,4089899460,654893484,3869125040,2080745988,5701463000,3168317076,3982874964,1140254200,3062523218,2997179164,8178592356,684398898,227216640,2550837410,28506355]⟩,⟨[fz0,fz1,fz26,fz16,fz17,fz27,fz3,fz4,fz34,fz38,fz29,fz10,fz22,fz30,fz25,fz46],[24,8179798920,1309786968,310550224,447642048,17397284328,6336634152,7965749928,1140254200,12119404764,3713849928,18637693112,1368797796,454433280,11096033148,28506355]⟩,⟨[fz0,fz1,fz26,fz16,fz17,fz27,fz3,fz4,fz38,fz29,fz10,fz22,fz30,fz25,fz59,fz52],[4,1363299820,218297828,431843104,445189623,2899547388,1056105692,1327624988,2019900794,248392373,3296324552,228132966,75738880,1849338858,17103813,39908897]⟩,⟨[fz0,fz36,fz35],[0,1,1]⟩]
private theorem fzk3:FQC.allOk 15 fzc3=true:=by decide +kernel
@[reducible] private noncomputable def fzc4:List FQC.C:=[⟨[fz0,fz1,fz26,fz16,fz27,fz3,fz4,fz38,fz9,fz10,fz22,fz30,fz25,fz59,fz53,fz40],[190,64756741450,10369146830,41639635320,135394260135,50165020370,63062186930,27720757300,68224530415,115387002150,10836315885,3597596800,19619065340,235122947,412163463,32945144810]⟩,⟨[fz0,fz1,fz26,fz15,fz3,fz4,fz34,fz38,fz29,fz9,fz10,fz21,fz22,fz30,fz25,fz41],[2,681649910,109148914,784533378,528052846,663812494,285063550,130303803,346790998,879646594,945618456,1557734470,114066483,37869440,45022835,28506355]⟩,⟨[fz0,fz1,fz26,fz16,fz17,fz27,fz3,fz4,fz34,fz38,fz9,fz10,fz22,fz30,fz25,fz42],[2,681649910,109148914,834896540,346790998,855222650,528052846,663812494,285063550,415399353,594551044,1363098726,114066483,37869440,330118385,28506355]⟩,⟨[fz0,fz1,fz26,fz16,fz17,fz27,fz3,fz4,fz38,fz29,fz10,fz22,fz30,fz25,fz59,fz44],[4,1363299820,218297828,431843104,445189623,2899547388,1056105692,1327624988,2019900794,248392373,3296324552,228132966,75738880,1849338858,17103813,39908897]⟩,⟨[fz0,fz1,fz26,fz16,fz17,fz27,fz3,fz4,fz34,fz38,fz9,fz10,fz22,fz30,fz25,fz45],[12,4089899460,654893484,3869125040,2080745988,5701463000,3168317076,3982874964,1140254200,3062523218,2997179164,8178592356,684398898,227216640,2550837410,28506355]⟩,⟨[fz0,fz1,fz26,fz16,fz17,fz27,fz3,fz4,fz34,fz38,fz29,fz10,fz22,fz30,fz25,fz46],[24,8179798920,1309786968,310550224,447642048,17397284328,6336634152,7965749928,1140254200,12119404764,3713849928,18637693112,1368797796,454433280,11096033148,28506355]⟩,⟨[fz0,fz36,fz35],[0,1,1]⟩,⟨[fz0,fz1,fz26,fz16,fz27,fz3,fz4,fz38,fz9,fz10,fz22,fz30,fz25,fz59,fz54,fz40],[400,136329982000,21829782800,102413503560,295019242020,105610569200,132762498800,68338183420,133651895980,260274255600,22813296600,7573888000,51281989820,755309444,412163463,69358199600]⟩,⟨[fz0,fz1,fz26,fz15,fz3,fz4,fz34,fz38,fz29,fz9,fz10,fz21,fz22,fz30,fz25,fz41],[2,681649910,109148914,784533378,528052846,663812494,285063550,130303803,346790998,879646594,945618456,1557734470,114066483,37869440,45022835,28506355]⟩,⟨[fz0,fz1,fz26,fz27,fz3,fz4,fz34,fz37,fz38,fz29,fz9,fz10,fz22,fz30,fz25,fz42],[2,681649910,109148914,1202013648,528052846,663812494,285063550,70657272,832847623,346790998,177102774,1363098726,114066483,37869440,747566655,28506355]⟩,⟨[fz0,fz1,fz26,fz16,fz17,fz27,fz3,fz4,fz38,fz29,fz10,fz22,fz30,fz25,fz59,fz44],[4,1363299820,218297828,431843104,445189623,2899547388,1056105692,1327624988,2019900794,248392373,3296324552,228132966,75738880,1849338858,17103813,39908897]⟩,⟨[fz0,fz1,fz26,fz17,fz27,fz3,fz4,fz34,fz38,fz29,fz9,fz10,fz22,fz30,fz25,fz45],[12,4089899460,654893484,146183468,7636025520,3168317076,3982874964,1140254200,4997085738,1934562520,1062616644,8178592356,684398898,227216640,4485399930,28506355]⟩,⟨[fz0,fz1,fz26,fz16,fz17,fz27,fz3,fz4,fz34,fz38,fz29,fz10,fz22,fz30,fz25,fz46],[24,8179798920,1309786968,310550224,447642048,17397284328,6336634152,7965749928,1140254200,12119404764,3713849928,18637693112,1368797796,454433280,11096033148,28506355]⟩,⟨[fz74,fz26,fz15,fz2,fz3,fz19,fz4,fz5,fz38,fz75,fz76,fz70,fz64,fz71,fz25,fz77],[6,327446742,1328855770,6166992794,791186912,792971626,1991437482,171038130,3029851191,2044949730,11032297220,7109695490,2063647618,113608320,2774008287,6852674008]⟩,⟨[fz74,fz26,fz15,fz2,fz3,fz19,fz4,fz5,fz38,fz75,fz76,fz70,fz64,fz71,fz25,fz77],[6,327446742,1328855770,6166992794,791186912,792971626,1991437482,171038130,3029851191,2044949730,11032297220,7109695490,2063647618,113608320,2774008287,6852674008]⟩,⟨[fz74,fz24,fz25],[0,1,1]⟩,⟨[fz74,fz26,fz15,fz3,fz19,fz4,fz5,fz60,fz75,fz76,fz70,fz64,fz71,fz24,fz79,fz77],[3,163723371,3747924282,395593456,396485813,995718741,85519065,3029851191,1022474865,5516148610,471351348,1031823809,56804160,127921452,3083496397,3426337004]⟩,⟨[fz74,fz26,fz15,fz3,fz19,fz4,fz5,fz60,fz75,fz76,fz70,fz64,fz71,fz24,fz79,fz77],[3,163723371,3747924282,395593456,396485813,995718741,85519065,3029851191,1022474865,5516148610,471351348,1031823809,56804160,127921452,3083496397,3426337004]⟩,⟨[fz74,fz26,fz15,fz2,fz3,fz19,fz4,fz5,fz60,fz38,fz75,fz76,fz70,fz80,fz81,fz82],[3,163723371,664427885,6509833401,395593456,396485813,995718741,85519065,2774008287,127921452,1022474865,2089811606,3554847745,3426337004,56498933,56804160]⟩,⟨[fz74,fz1,fz15,fz2,fz27,fz96,fz3,fz4,fz5,fz6,fz8,fz70,fz83,fz97,fz98,fz99],[6,2044949730,4216671648,9338879298,396485813,396485813,1584158538,1991437482,171038130,255842904,6059702382,10281581994,(-451991464),4718000526,327446742,113608320]⟩,⟨[fz74,fz106,fz97],[0,1,1]⟩,⟨[fz74,fz1,fz26,fz15,fz2,fz3,fz19,fz4,fz5,fz6,fz70,fz97,fz121,fz124,fz127,fz128],[3,1022474865,163723371,4090764889,6509833401,395593456,396485813,995718741,85519065,127921452,3554847745,2359000263,(-56498933),56804160,3426337004,3029851191]⟩,⟨[fz74,fz1,fz26,fz15,fz2,fz3,fz19,fz4,fz5,fz61,fz97,fz121,fz124,fz131,fz24,fz132],[3,1022474865,163723371,4219275630,2954985656,395593456,396485813,995718741,85519065,3554847745,2359000263,(-56498933),56804160,524996554,127921452,3426337004]⟩,⟨[fz74,fz1,fz26,fz2,fz16,fz3,fz4,fz5,fz6,fz70,fz97,fz134,fz139,fz128,fz144,fz145],[2,681649910,109148914,8124361028,2198528842,528052846,663812494,57012710,85280968,5625722840,1572666842,(-169827893),37869440,2019900794,2812872420,792971626]⟩,⟨[fz74,fz1,fz26,fz15,fz16,fz18,fz19,fz4,fz5,fz6,fz70,fz97,fz134,fz139,fz128,fz146],[1,340824955,54574457,810116412,1695584219,439191682,703218105,331906247,28506355,42640484,596308798,786333421,266695106,18934720,1009950397,1713168502]⟩,⟨[fz74,fz24,fz25],[0,1,1]⟩,⟨[fz74,fz24,fz25],[0,1,1]⟩,⟨[fz74,fz24,fz25],[0,1,1]⟩,⟨[fz74,fz7,fz165,fz166],[0,2,1,1]⟩,⟨[fz74,fz128,fz167,fz164],[0,2,1,1]⟩]
private theorem fzk4:FQC.allOk 15 fzc4=true:=by decide +kernel
@[reducible] private noncomputable def fzc5:List FQC.C:=[⟨[fz66,fz26,fz15,fz2,fz67,fz18,fz19,fz4,fz5,fz38,fz68,fz69,fz70,fz71,fz25,fz72,fz73],[10,545744570,9482436342,7963127814,5450757544,498274328,3138538558,3319062470,285063550,5049751985,3408249550,11119485308,4581815758,189347200,4623347145,2336527440,5450757544]⟩,⟨[fz66,fz26,fz15,fz2,fz67,fz18,fz19,fz4,fz5,fz38,fz68,fz69,fz70,fz64,fz71,fz25,fz73],[10,545744570,11351658294,7028516838,6852674008,965579816,3605844046,3319062470,285063550,5049751985,3408249550,9250263356,2712593806,584131860,189347200,4623347145,6852674008]⟩,⟨[fz66,fz26,fz15,fz2,fz67,fz18,fz19,fz4,fz5,fz78,fz68,fz69,fz71,fz24,fz79,fz72,fz73],[15,818616855,21096378150,5071968084,3126384331,747411492,4707807837,4978593705,427595325,5049751985,5112374325,16679227962,284020800,639607260,1822971652,3504791160,8176136316]⟩,⟨[fz66,fz26,fz15,fz2,fz16,fz67,fz18,fz19,fz4,fz5,fz78,fz68,fz69,fz64,fz71,fz24,fz73],[15,818616855,21096378150,6473884548,980861276,5229259027,1448369724,5408766069,4978593705,427595325,5049751985,5112374325,13875395034,876197790,284020800,639607260,10279011012]⟩,⟨[fz74,fz1,fz15,fz2,fz3,fz19,fz4,fz5,fz60,fz38,fz76,fz70,fz83,fz13,fz87,fz85,fz88],[3,1022474865,664427885,3083496397,395593456,396485813,995718741,85519065,2774008287,127921452,4493673745,3554847745,(-225995732),163723371,1713168502,56804160,1713168502]⟩,⟨[fz74,fz1,fz15,fz2,fz3,fz19,fz4,fz5,fz60,fz38,fz76,fz70,fz83,fz92,fz90,fz91,fz88],[3,1022474865,664427885,3083496397,395593456,396485813,995718741,85519065,2774008287,127921452,4493673745,3554847745,(-225995732),1713168502,163723371,56804160,1713168502]⟩,⟨[fz74,fz1,fz15,fz2,fz3,fz19,fz4,fz5,fz60,fz38,fz76,fz70,fz83,fz95,fz90,fz94,fz88],[3,1022474865,664427885,3083496397,395593456,396485813,995718741,85519065,2774008287,127921452,4493673745,3554847745,(-225995732),1713168502,163723371,56804160,1713168502]⟩,⟨[fz74,fz15,fz2,fz3,fz19,fz4,fz5,fz38,fz61,fz75,fz70,fz83,fz105,fz106,fz107,fz88,fz108],[3,3438436172,309488110,395593456,396485813,995718741,85519065,127921452,2774008287,1022474865,780839458,(-225995732),163723371,454451286,56804160,1713168502,1265424331]⟩,⟨[fz74,fz15,fz2,fz27,fz96,fz3,fz4,fz5,fz6,fz8,fz70,fz83,fz106,fz107,fz109,fz110,fz111],[6,4216671648,9338879298,396485813,396485813,1584158538,1991437482,171038130,255842904,6059702382,10281581994,(-451991464),908902572,113608320,327446742,568041600,(-2044949730)]⟩,⟨[fz74,fz15,fz2,fz27,fz96,fz3,fz4,fz5,fz6,fz8,fz70,fz83,fz107,fz109,fz110,fz112,fz113],[6,4216671648,9338879298,396485813,396485813,1584158538,1991437482,171038130,255842904,6059702382,10281581994,(-451991464),113608320,327446742,568041600,(-227252662),681649910]⟩,⟨[fz74,fz15,fz2,fz96,fz3,fz4,fz5,fz6,fz62,fz8,fz75,fz70,fz83,fz107,fz88,fz109,fz114],[5,2774295653,7575260802,207138613,1320132115,1659531235,142531775,213202420,739597387,4310154598,946705965,8567984995,(-130127091),94673600,473368000,272872285,757418810]⟩,⟨[fz66,fz16,fz17,fz67,fz18,fz19,fz69,fz115,fz116,fz117],[0,14,6,1,2,2,2,5,(-1),1]⟩,⟨[fz66,fz16,fz17,fz67,fz18,fz19,fz69,fz115,fz116,fz118],[0,14,6,1,2,2,2,5,(-1),1]⟩,⟨[fz66,fz1,fz16,fz67,fz18,fz19,fz4,fz5,fz6,fz78,fz69,fz70,fz115,fz116,fz119,fz13,fz120],[3,1022474865,11767517938,1964860562,2127691458,2919770727,995718741,85519065,127921452,1009950397,3590621655,4219275630,4595043783,(-2974810959),1205143524,163723371,56804160]⟩,⟨[fz66,fz16,fz17,fz67,fz18,fz19,fz69,fz116,fz121,fz122],[0,14,6,6,2,2,12,(-6),1,10]⟩,⟨[fz66,fz1,fz26,fz16,fz67,fz18,fz4,fz5,fz38,fz78,fz69,fz123,fz116,fz121,fz124,fz125,fz126],[8,2726599640,436595656,863773288,415710420,3941170684,2655249976,228050840,341123872,2465785144,5525705828,3026691034,(-5908186598),834033945,151477760,14278092714,13568013728]⟩,⟨[fz66,fz16,fz18,fz19,fz69,fz70,fz116,fz121,fz127,fz129,fz130],[0,14,2,2,12,6,(-6),1,6,6,16]⟩,⟨[fz66,fz1,fz15,fz2,fz16,fz67,fz18,fz19,fz4,fz5,fz6,fz78,fz69,fz116,fz133,fz13,fz91],[15,5112374325,21096378150,6473884548,980861276,5229259027,1448369724,5408766069,4978593705,427595325,639607260,5049751985,8763020709,(-10279011012),1430673837,818616855,284020800]⟩,⟨[fz66,fz33,fz16,fz17,fz67,fz18,fz19,fz69,fz116,fz134,fz135],[0,10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[fz66,fz16,fz67,fz18,fz19,fz69,fz70,fz116,fz134,fz136,fz137],[0,14,6,2,2,12,6,(-6),1,16,6]⟩,⟨[fz66,fz1,fz26,fz2,fz18,fz4,fz5,fz6,fz123,fz116,fz138,fz134,fz139,fz140,fz128,fz141,fz79],[4,1363299820,218297828,2881495564,529837560,1327624988,114025420,170561936,792971626,(-792971626),1559390432,56830027,75738880,9665502428,4039801588,6418672466,3682501492]⟩,⟨[fz66,fz33,fz69,fz116,fz134,fz141,fz142,fz143],[0,10,12,(-6),1,10,(-6),2]⟩,⟨[fz66,fz16,fz18,fz19,fz69,fz70,fz116,fz134,fz129,fz147,fz49],[0,56,8,8,8,24,(-4),(-1),4,20,24]⟩,⟨[fz66,fz1,fz26,fz16,fz18,fz19,fz4,fz5,fz60,fz69,fz116,fz134,fz139,fz24,fz129,fz147,fz148],[6,2044949730,327446742,1825182142,1442532496,3026691034,1991437482,171038130,6059702382,4368392890,(-4543196708),464371459,113608320,255842904,4543196708,2157961516,8438551260]⟩,⟨[fz66,fz69,fz116,fz134,fz129,fz149,fz150],[0,8,(-4),1,4,4,8]⟩,⟨[fz66,fz1,fz26,fz15,fz2,fz3,fz4,fz5,fz60,fz116,fz138,fz134,fz139,fz149,fz79,fz31,fz151],[2,681649910,109148914,2919451630,3522009804,528052846,663812494,35692468,1806698374,106601210,1785869262,108365921,37869440,1965584936,3427193998,21320242,1806698374]⟩,⟨[fz66,fz1,fz16,fz67,fz3,fz4,fz28,fz78,fz70,fz152,fz153,fz138,fz154,fz13,fz155,fz31,fz156],[6,2044949730,23833897618,668157356,1584158538,1991437482,107077404,1806698374,2302832094,682658232,7501487286,1987367598,(-1363245747),327446742,113608320,63960726,7245258432]⟩,⟨[fz66,fz15,fz2,fz7,fz116,fz138,fz154,fz31,fz157,fz158,fz159,fz40],[0,105,48,2,60,120,(-10),1,100,4,1,55]⟩,⟨[fz66,fz1,fz15,fz2,fz3,fz4,fz70,fz152,fz116,fz138,fz154,fz13,fz155,fz31,fz128,fz158,fz160],[2,681649910,1221905813,4008884743,528052846,663812494,3427193998,1551185841,4213734226,3795391930,(-739954993),109148914,37869440,57012710,1735313438,142769872,724886847]⟩,⟨[fz66,fz1,fz16,fz3,fz4,fz70,fz116,fz161,fz138,fz154,fz13,fz155,fz31,fz157,fz128,fz158,fz162],[4,1363299820,31589795128,1056105692,1327624988,38444183124,570127100,9782935932,43417331612,(-11744244563),218297828,75738880,114025420,12682483320,3470626876,285539744,41057338308]⟩,⟨[fz66,fz1,fz15,fz2,fz3,fz4,fz70,fz116,fz138,fz154,fz13,fz155,fz31,fz157,fz128,fz158,fz163],[1,340824955,560246833,4331221133,264026423,331906247,1713596999,142531775,1071396971,121106338,54574457,18934720,28506355,724886847,867656719,71384936,1964335338]⟩,⟨[fz66,fz1,fz16,fz3,fz4,fz28,fz70,fz152,fz116,fz138,fz154,fz13,fz155,fz31,fz157,fz128,fz162],[1,340824955,2408131977,264026423,331906247,17846234,4121728976,1776500208,5400647463,4481627515,(-1264807520),54574457,18934720,10660121,867656719,903349187,4150399582]⟩]
private theorem fzk5:FQC.allOk 16 fzc5=true:=by decide +kernel
@[reducible] private noncomputable def fzc6:List FQC.C:=[⟨[fz66,fz1,fz15,fz2,fz16,fz67,fz18,fz19,fz4,fz5,fz6,fz78,fz69,fz83,fz13,fz84,fz85,fz86],[15,5112374325,21096378150,6473884548,980861276,5229259027,1448369724,5408766069,4978593705,427595325,639607260,5049751985,8763020709,5722695348,818616855,2569752753,284020800,2569752753]⟩,⟨[fz66,fz1,fz15,fz2,fz16,fz67,fz18,fz19,fz4,fz5,fz6,fz78,fz69,fz83,fz89,fz90,fz91,fz86],[15,5112374325,21096378150,6473884548,980861276,5229259027,1448369724,5408766069,4978593705,427595325,639607260,5049751985,8763020709,5722695348,2569752753,818616855,284020800,2569752753]⟩,⟨[fz66,fz1,fz15,fz2,fz16,fz67,fz18,fz19,fz4,fz5,fz6,fz78,fz69,fz83,fz93,fz90,fz94,fz86],[15,5112374325,21096378150,6473884548,980861276,5229259027,1448369724,5408766069,4978593705,427595325,639607260,5049751985,8763020709,5722695348,2569752753,818616855,284020800,2569752753]⟩,⟨[fz66,fz15,fz2,fz67,fz19,fz4,fz5,fz6,fz78,fz100,fz68,fz70,fz83,fz101,fz102,fz103,fz104,fz86],[1,1256032206,523135192,358425621,264026423,331906247,28506355,42640484,238566607,147125288,340824955,150393004,188397060,67132924,54574457,748475990,18934720,149248057]⟩]
private theorem fzk6:FQC.allOk 17 fzc6=true:=by decide +kernel
@[reducible] private noncomputable def fzc7:List FQC.C:=[⟨[fz66,fz1,fz15,fz2,fz3,fz4,fz70,fz116,fz138,fz154,fz13,fz155,fz31,fz157,fz128,fz163,fz164],[1,340824955,560246833,4331221133,264026423,331906247,1713596999,142531775,1071396971,121106338,54574457,18934720,28506355,724886847,867656719,1964335338,71384936]⟩,⟨[fz66,fz1,fz15,fz2,fz3,fz4,fz28,fz70,fz116,fz138,fz154,fz13,fz155,fz157,fz128,fz163,fz166],[1,340824955,674272253,2079219088,264026423,331906247,28506355,1713596999,28506355,843346131,35587273,54574457,18934720,952937687,924669429,710055718,42640484]⟩,⟨[fz66,fz1,fz3,fz4,fz28,fz60,fz61,fz70,fz152,fz116,fz138,fz154,fz13,fz155,fz31,fz129,fz168],[2,681649910,528052846,663812494,35692468,397362955,1409335419,2017858579,1477800625,2500495762,662455866,(-454415249),109148914,37869440,21320242,2075199791,2415086144]⟩,⟨[fz66,fz1,fz15,fz2,fz3,fz4,fz28,fz61,fz116,fz161,fz138,fz154,fz13,fz155,fz31,fz131,fz169],[10,3408249550,30526893932,286706060,2640264230,3319062470,178462340,17135969990,711468390,2358202084,18719079326,(-2272076245),545744570,189347200,106601210,8102478120,11034769274]⟩,⟨[fz66,fz1,fz16,fz67,fz3,fz4,fz38,fz70,fz152,fz153,fz138,fz154,fz13,fz155,fz25,fz170,fz156],[2,681649910,5360345094,707844790,528052846,663812494,1009950397,1054635788,140927080,1933225826,1008958522,(-454891443),109148914,37869440,924669429,28506355,1899141712]⟩,⟨[fz66,fz1,fz2,fz3,fz4,fz38,fz70,fz116,fz138,fz154,fz13,fz155,fz25,fz171,fz170,fz157,fz172],[10,3408249550,14870810162,2640264230,3319062470,5049751985,17135969990,10767161665,29397657540,(-4363032505),545744570,189347200,4623347145,7253268625,351389304,10324986515,417715058]⟩,⟨[fz66,fz1,fz15,fz2,fz3,fz4,fz38,fz70,fz116,fz138,fz154,fz13,fz155,fz25,fz171,fz157,fz173],[2,681649910,1405557216,5925832186,528052846,663812494,1009950397,3427193998,396485813,2365638468,(-169827893),109148914,37869440,924669429,396485813,2416386607,57012710]⟩,⟨[fz66,fz1,fz2,fz67,fz3,fz4,fz38,fz152,fz116,fz138,fz154,fz13,fz155,fz25,fz174,fz175,fz79],[18,6134849190,9412528211,3958409673,4752475614,5974312446,9089553573,9684719319,22530176334,20475476970,(-4094022987),982340226,340824960,8322024861,8246028433,256557195,44221918315]⟩,⟨[fz66,fz33,fz2,fz153,fz176,fz177,fz142],[0,2,1,1,1,(-3),1]⟩,⟨[fz66,fz1,fz15,fz16,fz3,fz4,fz38,fz70,fz152,fz116,fz138,fz154,fz13,fz155,fz25,fz178,fz179],[2,681649910,3292358416,2099652788,528052846,663812494,1009950397,5526846786,2276072688,5663507920,3795391930,(-739954993),109148914,37869440,924669429,1449773694,57012710]⟩,⟨[fz66,fz1,fz15,fz16,fz3,fz4,fz38,fz70,fz152,fz116,fz138,fz154,fz13,fz155,fz25,fz178,fz179],[2,681649910,3292358416,2099652788,528052846,663812494,1009950397,5526846786,2276072688,5663507920,3795391930,(-739954993),109148914,37869440,924669429,1449773694,57012710]⟩,⟨[fz66,fz1,fz26,fz15,fz16,fz3,fz4,fz28,fz38,fz78,fz70,fz152,fz116,fz153,fz138,fz180,fz181],[6,2044949730,327446742,6057223678,3559491120,1584158538,1991437482,171038130,255842904,1849338858,3915940632,1363574920,2412424032,2018948406,4088548910,851559939,113608320]⟩,⟨[fz66,fz1,fz26,fz15,fz16,fz3,fz4,fz28,fz38,fz78,fz70,fz152,fz116,fz153,fz138,fz82,fz182],[6,2044949730,327446742,6057223678,3559491120,1584158538,1991437482,171038130,255842904,1849338858,3915940632,1363574920,2412424032,2018948406,4088548910,113608320,851559939]⟩,⟨[fz66,fz26,fz15,fz2,fz3,fz19,fz4,fz5,fz6,fz7,fz78,fz70,fz152,fz116,fz183,fz184,fz185],[3,163723371,3362978063,2631504933,282595590,509483679,995718741,85519065,127921452,2279151114,1769667435,1333188846,476891279,(-338993598),(-1249026914),(-1022474865),56804160]⟩,⟨[fz66,fz26,fz15,fz2,fz3,fz19,fz4,fz5,fz6,fz7,fz78,fz70,fz152,fz116,fz186,fz187,fz185],[3,163723371,3362978063,2631504933,282595590,509483679,995718741,85519065,127921452,2279151114,1769667435,1333188846,476891279,(-338993598),(-908201959),340824955,56804160]⟩,⟨[fz66,fz26,fz15,fz2,fz67,fz3,fz19,fz4,fz5,fz6,fz78,fz70,fz152,fz116,fz188,fz114,fz185],[3,163723371,2603261025,3391221971,759717038,282595590,509483679,995718741,85519065,127921452,1009950397,2092905884,476891279,(-338993598),226552049,1022474865,56804160]⟩]
private theorem fzk7:FQC.allOk 16 fzc7=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower

set_option linter.all false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cashF512x68p5bc46d4972:Rules53 .f 512 ⟨1513345517,1249319094,-1713596999,339655786,1066780424,-1406420210,-56830027,0,340824955,2812845420,28506355,42640484,-786333421,331906247,54574457,0,18934720⟩:=by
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
  ·exact Int.not_lt.mp fun ζ=>FQC.f14 fzk0 0 ⟨ζ,h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kz,t0,l0,y0,trivial⟩
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk1 0 ⟨ζ,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,d0x0,trivial⟩
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f14 fzk0 1 ⟨ζ,d0x0,d1x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk1 1 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,ez,ezr,erz,az,t0,y0,d1x1,trivial⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f14 fzk0 2 ⟨ζ,d1x0,d2x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk1 2 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ez,ezr,erz,az,hz.hw,t0,y0,d0x0,d2x1,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk1 3 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,t0,y0,d0x0,d1x1,trivial⟩
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQC.f14 fzk0 3 ⟨ζ,d1x0,d2x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk1 4 ⟨ζ,d1x1,d2x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk1 5 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,erz,t0,y0,d1x0,d1x3,d2x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk1 6 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk1 7 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,hz.hw,t0,y0,d2x1,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk1 8 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,hz.hw,t0,y0,d1x2,d2x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk1 9 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,hz.hw,t0,y0,d2x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk1 10 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,hz.hw,t0,y0,d2x0,trivial⟩
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQC.f14 fzk0 4 ⟨ζ,d1x0,d2x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk1 11 ⟨ζ,d1x1,d2x0,trivial⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQC.f14 fzk0 5 ⟨ζ,d1x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk1 12 ⟨ζ,d1x1,d3x0,trivial⟩
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQC.f14 fzk0 6 ⟨ζ,d1x0,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk1 13 ⟨ζ,d1x1,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk1 14 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,t0,y0,d1x0,d1x3,d3x0,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk1 15 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,d1x0,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk1 16 ⟨ζ,h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,t0,y0,d2x0,d4x0,d4x1,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk1 17 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,d1x0,d1x3,d2x0,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk1 18 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,d1x0,d2x0,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk1 19 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0,d4x0,trivial⟩
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQC.f14 fzk0 7 ⟨ζ,d1x0,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk1 20 ⟨ζ,d1x1,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk1 21 ⟨ζ,h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,d1x0,d1x3,d2x0,d3x1,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk1 22 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,d1x0,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk1 23 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,d1x0,d2x0,d4x1,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk1 24 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,d1x0,d1x3,d2x0,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk1 25 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,d1x0,d2x0,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk1 26 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,d1x0,d2x0,d4x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk1 27 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,d1x0,d1x3,d2x0,d3x0,trivial⟩
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQC.f14 fzk0 8 ⟨ζ,d1x0,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk1 28 ⟨ζ,d1x1,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk1 29 ⟨ζ,h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,d1x0,d1x3,d2x0,d3x0,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk1 30 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,d1x0,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk1 31 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,d1x0,d2x0,d4x1,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk2 0 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,d1x0,d1x3,d2x0,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk2 1 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,d1x0,d2x0,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk2 2 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,d1x0,d2x0,d4x0,trivial⟩
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQC.f14 fzk0 9 ⟨ζ,d1x0,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk2 3 ⟨ζ,d1x1,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk2 4 ⟨ζ,h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,d1x0,d1x3,d2x0,d3x0,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk2 5 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk2 6 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,d1x0,d2x0,d4x1,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk2 7 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,d1x0,d1x3,d2x0,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk2 8 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,d1x0,d2x0,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk2 9 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0,d4x0,trivial⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQC.f14 fzk0 10 ⟨ζ,d1x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk2 10 ⟨ζ,d1x1,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk2 11 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d1x0,d1x3,d2x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk2 12 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,hz.hw,t0,y0,d2x0,d3x0,d3x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk2 13 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,hz.hw,t0,y0,d1x3,d2x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk2 14 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,hz.hw,t0,y0,d1x3,d2x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk2 15 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,hz.hw,t0,y0,d1x2,d2x0,d3x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk2 16 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,erz,t0,y0,d1x0,d1x2,d1x3,trivial⟩
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQC.f14 fzk0 11 ⟨ζ,d1x0,d2x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk2 17 ⟨ζ,d1x1,d2x0,trivial⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQC.f14 fzk0 12 ⟨ζ,d1x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk2 18 ⟨ζ,d1x1,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk2 19 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d1x0,d1x3,d2x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk2 20 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.bi,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,t0,y0,d1x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk2 21 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,t0,y0,d3x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk2 22 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,erz,hz.hw,t0,y0,d1x3,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk2 23 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,t0,y0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk2 24 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,t0,y0,d3x0,trivial⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQC.f14 fzk0 13 ⟨ζ,d1x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk2 25 ⟨ζ,d1x1,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk2 26 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,d1x0,d2x0,d2x1,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk2 27 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,ezr,erz,t0,y0,d1x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk2 28 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,erz,t0,y0,d1x0,d3x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk2 29 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,ezr,erz,t0,y0,d1x0,d1x3,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk2 30 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,d1x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk2 31 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d1x0,d3x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk3 0 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,ezr,erz,t0,y0,d1x0,d1x3,d2x0,trivial⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQC.f14 fzk0 14 ⟨ζ,d1x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk3 1 ⟨ζ,d1x1,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk3 2 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,d1x0,d1x3,d2x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk3 3 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,ezr,erz,t0,y0,d1x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk3 4 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,d1x0,d3x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk3 5 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,ezr,erz,t0,y0,d1x0,d1x3,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk3 6 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,d1x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk3 7 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d1x0,d3x0,trivial⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQC.f14 fzk0 15 ⟨ζ,d1x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk3 8 ⟨ζ,d1x1,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk3 9 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,d1x0,d1x3,d2x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk3 10 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.bi,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,t0,y0,d1x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk3 11 ⟨ζ,h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,ezr,erz,t0,y0,d1x0,d3x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk3 12 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,ezr,erz,t0,y0,d1x0,d1x3,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk3 13 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,erz,t0,y0,d1x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk3 14 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d1x0,d3x0,trivial⟩
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQC.f14 fzk0 16 ⟨ζ,d1x0,d2x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk3 15 ⟨ζ,d1x1,d2x0,trivial⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQC.f14 fzk0 17 ⟨ζ,d1x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk3 16 ⟨ζ,d1x1,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk3 17 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d1x0,d1x3,d2x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk3 18 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.bi,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,t0,y0,d1x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk3 19 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,t0,y0,d3x0,d3x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk3 20 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,t0,y0,d1x0,d1x3,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk3 21 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,t0,y0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk3 22 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,t0,y0,d3x0,trivial⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQC.f14 fzk0 18 ⟨ζ,d1x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk3 23 ⟨ζ,d1x1,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk3 24 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,d1x0,d1x3,d2x1,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk3 25 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d1x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk3 26 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,d1x0,d3x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk3 27 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,t0,y0,d1x0,d1x3,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk3 28 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,d1x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk3 29 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d1x0,d3x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk3 30 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,t0,y0,d1x0,d1x3,d2x0,trivial⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQC.f14 fzk0 19 ⟨ζ,d1x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk3 31 ⟨ζ,d1x1,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk4 0 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,d1x0,d1x3,d2x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk4 1 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.bi,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,t0,y0,d1x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk4 2 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,d1x0,d3x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk4 3 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,t0,y0,d1x0,d1x3,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk4 4 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,d1x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk4 5 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d1x0,d3x0,trivial⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQC.f14 fzk0 20 ⟨ζ,d1x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk4 6 ⟨ζ,d1x1,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk4 7 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,d1x0,d1x3,d2x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk4 8 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.bi,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,t0,y0,d1x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk4 9 ⟨ζ,h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,ezr,erz,t0,y0,d1x0,d3x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk4 10 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,t0,y0,d1x0,d1x3,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk4 11 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,erz,t0,y0,d1x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk4 12 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d1x0,d3x0,trivial⟩
  ·have tf:4*(k-r+w)≤ -512:=by omega
   exact Int.not_lt.mp fun ζ=>FQC.f14 fzk0 21 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,um,ut,uv,uk,ez,kwz,tf,y0,trivial⟩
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
     ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk5 0 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,cm,hg,ie,z0x1,d0x0,d1x0,d2x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk4 13 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,cm,hg,ie,z0x0,z0x1,d0x0,d2x0,trivial⟩
    ·rcases more (by omega) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk5 1 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,cm,hg,ie,z0x0,z0x1,d0x0,d2x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk4 14 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,cm,hg,ie,z0x0,z0x1,d0x0,d2x0,trivial⟩
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk4 15 ⟨ζ,d0x0,d1x0,trivial⟩
    ·rcases hf with d2x0|d2x0
     ·rcases more (by omega) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk5 2 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,av,cm,hg,z0x1,d0x0,d0x1,d2x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk4 16 ⟨ζ,h.q.hL,h.q.he.1,h.bi,h.so,h.cz,h.pay.pos,um,cm,hg,ie,z0x0,z0x1,d0x0,d0x1,d3x0,trivial⟩
     ·rcases more (by omega) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk5 3 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,av,cm,hg,z0x0,z0x1,d0x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk4 17 ⟨ζ,h.q.hL,h.q.he.1,h.bi,h.so,h.cz,h.pay.pos,um,cm,hg,ie,z0x0,z0x1,d0x0,d0x1,d3x0,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk4 18 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,cm,hg,ie,gr,z0x0,z0x1,trivial⟩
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
    ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk6 0 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,hL,wax0,wax1,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk5 4 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,hL,wax0,wax1,d0x0,trivial⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk6 1 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,wax3,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk5 5 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax3,d0x0,trivial⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk6 2 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,wax3,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk5 6 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax3,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk4 19 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ue,ie,hk,g0x0,wax0,wax2,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk6 3 ⟨ζ,h.q.he.1,h.q.hi,h.q.ha,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ur,cm,ie,hk,hs,lmu,g0x0,y,d0x0,trivial⟩
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk5 7 ⟨ζ,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,cm,ie,hk,lmu,g0x0,y,d0x0,d1x0,trivial⟩
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk4 20 ⟨ζ,g0x0,d2x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk5 8 ⟨ζ,h.q.he.1,h.q.hi,h.q.hr,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ue,ie,hk,g0x0,y,d1x0,d1x1,d2x1,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk5 9 ⟨ζ,h.q.he.1,h.q.hi,h.q.hr,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ue,ie,hk,y,d1x0,d1x1,d2x0,d2x1,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk5 10 ⟨ζ,h.q.he.1,h.q.hi,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,uk,ue,cm,ie,hk,y,d0x0,d1x0,d2x1,trivial⟩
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
   ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk5 11 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk5 12 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk5 13 ⟨ζ,h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hw,high.eq,wax0,wax1,wax2,trivial⟩
   ·rcases splitGap53 h.q.hp (by decide) (230) with d0x0|d0x0
    ·rcases step53 r (460) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk5 14 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk5 15 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,d0x0,d1x0,trivial⟩
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk4 21 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax1,d0x0,d1x0,trivial⟩
     ·rcases step53 r (462) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk5 16 ⟨ζ,h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,d0x0,d1x2,d2x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk4 22 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,uv,g0x0,wax0,wax1,d1x0,d1x1,d2x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk5 17 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,high.eq,wax0,wax1,wax3,trivial⟩
   ·rcases step53 r (358) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (178) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk5 18 ⟨ζ,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk5 19 ⟨ζ,h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d0x0,d1x0,trivial⟩
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (179) with d2x0|d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk5 20 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,la,high.eq,g0x0,wax0,wax2,d0x0,d1x0,d2x0,d3x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk5 21 ⟨ζ,h.q.he.2,hg,high.eq,wax0,d2x0,d3x1,d3x3,trivial⟩
      ·rcases step53 w (666) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk4 23 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax2,d1x0,d2x0,d3x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk4 24 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax2,d1x0,d3x0,trivial⟩
     ·rcases step53 k (333) with d2x0|d2x0
      ·rcases step53 e (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk5 22 ⟨ζ,h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,d1x2,d2x0,d3x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk5 23 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax2,d1x1,d1x2,d2x0,d3x0,trivial⟩
      ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk4 25 ⟨ζ,d1x1,d3x0,trivial⟩
       ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk4 26 ⟨ζ,d1x1,d4x0,trivial⟩
        ·rcases step53 r (360) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk5 24 ⟨ζ,hg,high.eq,wax0,d1x2,d2x0,d5x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk5 25 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,um,high.eq,g0x0,wax0,wax2,d2x0,d3x1,d4x1,d5x0,trivial⟩
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk4 27 ⟨ζ,d0x0,d1x0,trivial⟩
     ·rcases splitGap53 h.q.hp (by decide) (170) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk5 26 ⟨ζ,h.q.hc,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.floor,av,ie,lm,high.w2,g0x0,wax0,wax1,wax2,d1x1,d2x0,trivial⟩
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases splitGap53 h.modT (by decide) (170) with d4x0|d4x0
        ·rcases step53 p (658) with d5x0|d5x0
         ·rcases step53 a (1) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk5 27 ⟨ζ,h.q.he.1,h.q.hi,un,high.eq,g0x0,wax0,d1x1,d2x0,d4x0,d5x0,d6x0,trivial⟩
          ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk5 28 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d3x0,d4x0,d6x0,trivial⟩
         ·rcases step53 k (426) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk5 29 ⟨ζ,h.q.hc,h.q.hv.1,h.bi,h.cz,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,d1x1,d2x0,d3x0,d4x0,d6x0,trivial⟩
          ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk5 30 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,ie,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x0,d3x0,d4x0,d6x0,trivial⟩
        ·rcases step53 k (426) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk5 31 ⟨ζ,h.q.hc,h.q.hv.1,h.bi,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x0,d3x0,d5x0,trivial⟩
         ·rcases step53 T (686) with d6x0|d6x0
          ·rcases splitGap53 h.modT (by decide) (171) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk7 0 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,ie,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x0,d3x0,d5x0,d7x0,trivial⟩
           ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk4 28 ⟨ζ,un,d6x0,d7x0,trivial⟩
          ·rcases splitGap53 h.modT (by decide) (171) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk4 29 ⟨ζ,d3x0,d6x0,d7x0,trivial⟩
           ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk7 1 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,d2x0,d3x0,d5x0,d7x0,trivial⟩
       ·rcases splitGap53 h.q.hp (by decide) (171) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk7 2 ⟨ζ,h.q.hc,h.bi,h.cz,h.pay.floor,um,uv,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d3x2,d4x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk7 3 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,uv,high.eq,high.w5,g0x0,wax0,wax1,wax2,d1x1,d3x0,d4x0,trivial⟩
    ·rcases splitGap53 h.q.hp (by decide) (170) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk7 4 ⟨ζ,h.q.hc,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,ie,lm,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,trivial⟩
     ·rcases step53 p (1679) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk7 5 ⟨ζ,h.q.hc,h.q.hi,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x0,d2x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk7 6 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d1x0,d2x0,trivial⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk7 7 ⟨ζ,h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk7 8 ⟨ζ,h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk7 9 ⟨ζ,h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk7 10 ⟨ζ,h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,trivial⟩
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQC.f16 fzk7 11 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk7 12 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQC.f16 fzk7 13 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ie,lm,high.eq,g0x0,g0x1,y,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQC.f16 fzk7 14 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ie,lm,high.eq,g0x0,g0x1,y,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQC.f16 fzk7 15 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,lm,high.eq,g0x0,g0x1,y,trivial⟩
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
