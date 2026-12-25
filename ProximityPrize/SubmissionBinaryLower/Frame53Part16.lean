import Mathlib.Tactic
import ProximityPrize.SubmissionBinaryLower.FarkasCore
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 2 (.v 0))) (.v 1))
private noncomputable def fr1:FQ.R:=.le (.k 0) (.neg (.v 1))
private noncomputable def fr2:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 0))
private noncomputable def fr3:FQ.R:=.le (.add (.add (.add (.sub (.add (.sub (.add (.add (.sub (.mul 5 (.v 2)) (.mul 3 (.v 3))) (.v 4)) (.mul 2 (.v 0))) (.mul 2 (.v 5))) (.mul 18 (.v 1))) (.mul 2 (.v 6))) (.mul 2 (.v 7))) (.v 8)) (.v 9)) (.neg (.k 1))
private noncomputable def fr4:FQ.R:=.le (.k 0) (.sub (.v 1) (.v 6))
private noncomputable def fr5:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 0))) (.v 5))
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr7:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 4)) (.mul 2 (.v 0))) (.mul 3 (.v 5))) (.v 1))
private noncomputable def fr8:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr9:FQ.R:=.le (.k 0) (.sub (.add (.v 2) (.mul 2 (.v 1))) (.v 12))
private noncomputable def fr10:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.mul 3 (.v 1))) (.v 13))
private noncomputable def fr11:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 3)) (.mul 2 (.v 14))) (.v 5))
private noncomputable def fr12:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 4)) (.mul 2 (.v 1))) (.mul 4 (.v 15))) (.v 12))
private noncomputable def fr13:FQ.R:=.le (.k 0) (.add (.v 2) (.mul 2 (.v 1)))
private noncomputable def fr14:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 2)) (.mul 20 (.v 14))) (.mul 3 (.v 4))) (.mul 6 (.v 0))) (.mul 2 (.v 5))) (.v 11)) (.mul 50 (.v 1))) (.mul 2 (.v 6)))
private noncomputable def fr15:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 7)) (.v 8)) (.v 10))
private noncomputable def fr16:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 15)) (.v 13)) (.mul 2 (.v 9)))
private noncomputable def fr17:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 2)) (.v 13)) (.v 9))
private noncomputable def fr18:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 1)) (.v 7)) (.v 10))
private noncomputable def fr19:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr20:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 1)) (.v 7)) (.v 10))
private noncomputable def fr21:FQ.R:=.le (.k 0) (.sub (.add (.v 7) (.v 8)) (.v 10))
private noncomputable def fr22:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.mul 3 (.v 1))) (.v 10))
private noncomputable def fr23:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 3)) (.mul 2 (.v 11))) (.v 5))
private noncomputable def fr24:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 7 (.v 2)) (.mul 4 (.v 3))) (.mul 2 (.v 11))) (.mul 2 (.v 4))) (.mul 4 (.v 0))) (.mul 3 (.v 5))) (.mul 25 (.v 1))) (.mul 3 (.v 6))) (.mul 4 (.v 7))) (.mul 2 (.v 8)))
private noncomputable def fr25:FQ.R:=.le (.k 0) (.add (.neg (.v 3)) (.mul 2 (.v 1)))
private noncomputable def fr26:FQ.R:=.le (.k 0) (.add (.neg (.v 10)) (.v 9))
private noncomputable def fr27:FQ.R:=.le (.k 0) (.sub (.add (.v 2) (.mul 2 (.v 1))) (.v 11))
private noncomputable def fr28:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.mul 3 (.v 1))) (.v 12))
private noncomputable def fr29:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 3)) (.mul 2 (.v 13))) (.v 5))
private noncomputable def fr30:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 4)) (.mul 2 (.v 1))) (.mul 4 (.v 14))) (.v 11))
private noncomputable def fr31:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 2)) (.mul 20 (.v 13))) (.mul 3 (.v 4))) (.mul 6 (.v 0))) (.mul 2 (.v 5))) (.v 10)) (.mul 50 (.v 1))) (.mul 2 (.v 6)))
private noncomputable def fr32:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 7 (.v 2)) (.mul 4 (.v 3))) (.mul 2 (.v 13))) (.mul 2 (.v 4))) (.mul 4 (.v 0))) (.mul 3 (.v 5))) (.mul 25 (.v 1))) (.mul 3 (.v 6))) (.mul 4 (.v 7))) (.mul 2 (.v 8)))
private noncomputable def fr33:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 14)) (.v 12)) (.mul 2 (.v 9)))
private noncomputable def fr34:FQ.R:=.le (.k 0) (.add (.neg (.v 12)) (.v 9))
private noncomputable def fr35:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr36:FQ.R:=.le (.k 0) (.neg (.v 5))
private noncomputable def fr37:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 0)) (.v 1))
private noncomputable def fr38:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 1))
private noncomputable def fr39:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 1))
private noncomputable def fr40:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.neg (.v 3)) (.v 5)) (.mul 2 (.v 1))) (.mul 2 (.v 10))) (.mul 2 (.v 11)))
private noncomputable def fr41:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 10))) (.mul 3 (.v 11)))
private noncomputable def fr42:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 1)) (.v 0)) (.v 5))
private noncomputable def fr43:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 10))) (.v 11))
private noncomputable def fr44:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 4) (.v 5)) (.v 1)) (.mul 2 (.v 13))) (.mul 2 (.v 10))) (.v 11))
private noncomputable def fr45:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.add (.neg (.v 4)) (.v 5)) (.v 1)) (.mul 2 (.v 13))) (.mul 2 (.v 10))) (.v 11))
private noncomputable def fr46:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.mul 2 (.v 4)) (.mul 2 (.v 0))) (.mul 2 (.v 5))) (.mul 2 (.v 13))) (.mul 2 (.v 10)))
private noncomputable def fr47:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 4) (.v 5)) (.v 1)) (.mul 2 (.v 14))) (.mul 2 (.v 10))) (.v 11))
private noncomputable def fr48:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.add (.neg (.v 4)) (.v 5)) (.v 1)) (.mul 2 (.v 14))) (.mul 2 (.v 10))) (.v 11))
private noncomputable def fr49:FQ.R:=.le (.k 0) (.add (.sub (.k 2) (.v 14)) (.v 12))
private noncomputable def fr50:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 13)) (.v 12)) (.mul 2 (.v 9)))
private noncomputable def fr51:FQ.R:=.le (.k 0) (.neg (.v 8))
private noncomputable def fr52:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 6)) (.v 13)) (.v 12))
private noncomputable def fr53:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.mul 2 (.v 4)) (.mul 2 (.v 0))) (.mul 2 (.v 5))) (.mul 2 (.v 14))) (.mul 2 (.v 10)))
private noncomputable def fr54:FQ.R:=.le (.k 0) (.add (.sub (.neg (.v 14)) (.v 12)) (.mul 2 (.v 9)))
private noncomputable def fr55:FQ.R:=.le (.k 0) (.add (.neg (.k 2)) (.v 8))
private noncomputable def fr56:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr57:FQ.R:=.le (.k 0) (.add (.neg (.v 1)) (.v 16))
private noncomputable def fr58:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.v 2) (.mul 2 (.v 14))) (.v 4)) (.mul 2 (.v 0))) (.v 11)) (.mul 6 (.v 1))) (.mul 2 (.v 6))) (.mul 4 (.v 7))) (.mul 2 (.v 8)))
private noncomputable def fr59:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 7 (.v 2)) (.mul 4 (.v 3))) (.mul 2 (.v 14))) (.mul 2 (.v 4))) (.mul 4 (.v 0))) (.mul 3 (.v 5))) (.mul 25 (.v 1))) (.mul 3 (.v 6))) (.mul 4 (.v 7))) (.mul 2 (.v 8)))
private noncomputable def fr60:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.neg (.v 3)) (.v 5)) (.mul 2 (.v 1))) (.mul 2 (.v 10))) (.mul 2 (.v 12)))
private noncomputable def fr61:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 4) (.v 5)) (.v 1)) (.mul 2 (.v 15))) (.mul 2 (.v 10))) (.v 12))
private noncomputable def fr62:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.add (.neg (.v 4)) (.v 5)) (.v 1)) (.mul 2 (.v 15))) (.mul 2 (.v 10))) (.v 12))
private noncomputable def fr63:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 4))) (.mul 4 (.v 0))) (.mul 2 (.v 5))) (.mul 2 (.v 1))) (.mul 4 (.v 15))) (.mul 8 (.v 10))) (.mul 2 (.v 16))) (.v 12))
private noncomputable def fr64:FQ.R:=.le (.k 0) (.add (.neg (.v 13)) (.v 9))
private noncomputable def fr65:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 5))
private noncomputable def fr66:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr67:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 1)) (.v 15))
private noncomputable def fr68:FQ.R:=.le (.k 0) (.add (.add (.add (.v 4) (.v 1)) (.mul 2 (.v 14))) (.v 11))
private noncomputable def fr69:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 5))
private noncomputable def fr70:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 0))) (.v 1))
private noncomputable def fr71:FQ.R:=.le (.k 0) (.add (.neg (.v 0)) (.v 1))
private noncomputable def fr72:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 0))
private noncomputable def fr73:FQ.R:=.le (.k 0) (.neg (.v 10))
private noncomputable def fr74:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 0)) (.v 5))
private noncomputable def fr75:FQ.R:=.le (.k 0) (.neg (.v 13))
private noncomputable def fr76:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr77:FQ.R:=.le (.k 0) (.add (.neg (.v 1)) (.v 14))
private noncomputable def fr78:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 13))) (.v 14)) (.v 15))
private noncomputable def fr79:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 3)) (.mul 2 (.v 12))) (.v 5))
private noncomputable def fr80:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 7 (.v 2)) (.mul 4 (.v 3))) (.mul 2 (.v 12))) (.mul 2 (.v 4))) (.mul 4 (.v 0))) (.mul 3 (.v 5))) (.mul 25 (.v 1))) (.mul 3 (.v 6))) (.mul 4 (.v 7))) (.mul 2 (.v 8)))
private noncomputable def fr81:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 13)) (.v 11)) (.mul 2 (.v 9)))
private noncomputable def fr82:FQ.R:=.le (.k 0) (.sub (.add (.v 4) (.mul 3 (.v 1))) (.v 15))
private noncomputable def fr83:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 12)) (.v 7)) (.v 13))
private noncomputable def fr84:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 2)) (.v 11)) (.v 9))
private noncomputable def fr85:FQ.R:=.le (.k 0) (.add (.neg (.v 1)) (.v 15))
private noncomputable def fr86:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 14))) (.v 15)) (.v 16))
private noncomputable def fr87:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 1)) (.v 15)) (.mul 4 (.v 11))) (.v 16))
private noncomputable def fr88:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 13)) (.v 7)) (.v 14))
private noncomputable def fr89:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 2)) (.v 12)) (.v 9))
private noncomputable def fr90:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul 2 (.v 4)) (.mul 2 (.v 0))) (.mul 3 (.v 5))) (.mul 2 (.v 1))) (.mul 2 (.v 11))) (.v 16))
private noncomputable def fr91:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 16))
private noncomputable def fr92:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 14)) (.v 7)) (.v 15))
private noncomputable def fr93:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 13)) (.v 12)) (.v 10))
private noncomputable def fr94:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 14))
private noncomputable def fr95:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 12))) (.v 15))
private noncomputable def fr96:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 2)) (.mul 20 (.v 13))) (.mul 3 (.v 4))) (.mul 6 (.v 0))) (.mul 2 (.v 5))) (.v 11)) (.mul 50 (.v 1))) (.mul 2 (.v 6)))
private noncomputable def fr97:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 10))) (.v 12))
private noncomputable def fr98:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 13))) (.v 17))
private noncomputable def fr99:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 1)) (.v 16)) (.mul 4 (.v 12))) (.v 17))
private noncomputable def fr100:FQ.R:=.le (.k 0) (.neg (.v 6))
private noncomputable def fr101:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 14)) (.v 13)) (.v 10))
private noncomputable def fr102:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 13))) (.v 16))
private noncomputable def fr103:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 1)) (.v 15)) (.mul 4 (.v 12))) (.v 16))
private noncomputable def fr104:FQ.R:=.le (.k 0) (.neg (.v 12))
private noncomputable def fr105:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 12))) (.v 16))
private noncomputable def fr106:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.k 1)) (.v 2)) (.mul 2 (.v 1))) (.v 11))
private noncomputable def fr107:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 4))) (.mul 4 (.v 0))) (.mul 2 (.v 5))) (.mul 2 (.v 1))) (.mul 4 (.v 14))) (.mul 8 (.v 10))) (.mul 2 (.v 15))) (.v 11))
private noncomputable def fr108:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 12))) (.v 14))
private noncomputable def fr109:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul 2 (.v 4)) (.mul 2 (.v 0))) (.mul 3 (.v 5))) (.mul 2 (.v 1))) (.mul 2 (.v 11))) (.v 14))
private noncomputable def fr110:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 10))
private noncomputable def fr111:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 1)) (.mul 2 (.v 0))) (.v 5))
private noncomputable def fr112:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.k 1)) (.v 1)) (.v 14))
private noncomputable def fr113:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 13))
private noncomputable def fr114:FQ.R:=.le (.k 0) (.sub (.add (.v 4) (.mul 3 (.v 1))) (.v 16))
private noncomputable def fr115:FQ.R:=.le (.k 0) (.neg (.v 0))
private noncomputable def fr116:FQ.R:=.le (.k 0) (.add (.neg (.k 2)) (.v 0))
private noncomputable def fr117:FQ.R:=.le (.k 0) (.add (.neg (.v 1)) (.v 7))
private noncomputable def fr118:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 7))
private noncomputable def fr119:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 5))) (.v 8))
private noncomputable def fr120:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 1)) (.v 7)) (.mul 4 (.v 4))) (.v 8))
private noncomputable def fr121:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 3))
private noncomputable def fr122:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 1)) (.mul 2 (.v 0))) (.v 2))
private noncomputable def fr123:FQ.R:=.le (.k 0) (.neg (.v 4))
private noncomputable def fr124:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 6)) (.v 5)) (.v 3))
private noncomputable def fr125:FQ.R:=.le (.k 0) (.add (.neg (.k 2)) (.v 6))
private noncomputable def fr126:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.k 1)) (.v 2)) (.mul 2 (.v 1))) (.v 12))
private noncomputable def fr127:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul 2 (.v 4)) (.mul 2 (.v 0))) (.mul 3 (.v 5))) (.mul 2 (.v 1))) (.mul 2 (.v 11))) (.v 15))
private noncomputable def fr128:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.k 1)) (.v 1)) (.v 13))
private noncomputable def fr129:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul 2 (.v 4)) (.mul 2 (.v 0))) (.mul 3 (.v 5))) (.mul 2 (.v 1))) (.mul 2 (.v 12))) (.v 17))
private noncomputable def fr130:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 15))
private noncomputable def fr131:FQ.R:=.le (.k 0) (.add (.v 1) (.v 14))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr0,fr1,fr2],[1,1,2]⟩,⟨[fr37,fr38,fr39],[1,1,2]⟩,⟨[fr70,fr2,fr56],[1,2,1]⟩,⟨[fr71,fr1,fr72],[1,1,1]⟩]
private theorem frk0:FQ.allOk 2 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15,fr16,fr17,fr1,fr18],[40,56,14,80,10,12,7,12,120,7,1,12,40,28,16,12,40]⟩,⟨[fr3,fr4,fr5,fr7,fr8,fr9,fr19,fr10,fr11,fr12,fr13,fr14,fr15,fr16,fr17,fr1,fr20],[40,56,14,10,12,7,80,12,120,7,1,12,40,28,16,12,40]⟩,⟨[fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr19,fr10,fr11,fr12,fr13,fr14,fr16,fr17,fr1,fr21],[40,56,14,40,10,12,7,40,12,120,7,1,12,28,16,12,40]⟩,⟨[fr3,fr4,fr66,fr67,fr5,fr7,fr6,fr27,fr28,fr29,fr68,fr31,fr32,fr33,fr69],[20,8,1,1,5,8,1,5,10,20,5,1,10,10,11]⟩,⟨[fr3,fr4,fr77,fr6,fr7,fr19,fr78,fr79,fr13,fr80,fr15,fr81,fr82,fr73,fr74,fr83,fr84,fr38],[8,10,9,4,5,32,9,16,26,2,4,8,9,0,9,28,8,9]⟩,⟨[fr3,fr4,fr77,fr94,fr6,fr7,fr8,fr28,fr95,fr29,fr96,fr32,fr82,fr73,fr74,fr93,fr34],[34,15,1,1,14,6,1,36,3,34,1,17,3,0,3,14,34]⟩,⟨[fr3,fr4,fr77,fr5,fr27,fr19,fr28,fr78,fr13,fr15,fr50,fr127,fr25,fr110,fr111,fr38,fr128],[2,4,1,1,2,2,1,1,7,2,1,1,6,2,0,1,3]⟩,⟨[fr3,fr4,fr85,fr130,fr8,fr19,fr28,fr29,fr13,fr96,fr32,fr15,fr33,fr110,fr111,fr35,fr131],[10,10,2,2,2,6,5,22,1,2,2,6,5,6,4,8,5]⟩]
private theorem frk1:FQ.allOk 16 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr3,fr4,fr22,fr23,fr13,fr24,fr25,fr26],[2,1,2,1,1,1,1,2]⟩]
private theorem frk2:FQ.allOk 12 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr3,fr4,fr7,fr6,fr27,fr28,fr29,fr30,fr31,fr32,fr33,fr34,fr1,fr35,fr36],[60,24,19,3,5,40,60,5,3,30,20,20,3,20,33]⟩,⟨[fr3,fr4,fr5,fr7,fr27,fr19,fr29,fr32,fr33,fr40,fr47,fr48,fr20,fr49],[2,1,1,1,3,4,1,1,1,1,1,0,4,1]⟩,⟨[fr3,fr4,fr5,fr7,fr27,fr19,fr28,fr29,fr32,fr15,fr40,fr47,fr48,fr53,fr20,fr54],[4,5,1,3,11,4,2,1,1,2,7,0,3,4,2,2]⟩,⟨[fr3,fr4,fr5,fr43,fr27,fr19,fr28,fr29,fr32,fr33,fr40,fr53,fr55],[4,5,1,3,11,4,2,1,1,2,7,1,2]⟩,⟨[fr3,fr4,fr6,fr27,fr19,fr28,fr29,fr13,fr68,fr32,fr15,fr33,fr73,fr74,fr75,fr38,fr76],[8,7,2,2,2,4,12,13,2,3,2,4,0,2,18,18,7]⟩,⟨[fr3,fr4,fr6,fr7,fr27,fr19,fr28,fr29,fr30,fr13,fr15,fr33,fr73,fr74,fr93,fr89],[1,2,7,1,1,1,3,3,1,1,1,4,0,2,6,7]⟩,⟨[fr3,fr4,fr6,fr7,fr27,fr28,fr108,fr29,fr32,fr109,fr73,fr74,fr93,fr34],[4,2,4,2,2,4,1,4,2,1,0,1,4,4]⟩,⟨[fr3,fr4,fr27,fr19,fr28,fr29,fr30,fr13,fr15,fr33,fr110,fr111,fr38,fr35,fr112,fr113],[2,4,1,2,1,6,1,8,2,1,2,2,12,8,3,12]⟩]
private theorem frk3:FQ.allOk 15 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr3,fr4,fr6,fr27,fr28,fr29,fr32,fr40,fr41,fr34,fr35,fr42],[6,3,2,3,6,3,3,3,1,6,1,1]⟩,⟨[fr3,fr4,fr43,fr27,fr28,fr15,fr40,fr44,fr45,fr46,fr34,fr18],[1,2,1,4,1,1,3,0,1,1,1,1]⟩,⟨[fr3,fr4,fr43,fr27,fr28,fr15,fr50,fr40,fr44,fr45,fr46,fr51,fr52],[2,4,2,8,2,4,1,6,0,2,2,2,1]⟩,⟨[fr3,fr4,fr43,fr27,fr19,fr28,fr50,fr40,fr44,fr45,fr46,fr34,fr35,fr21],[6,12,6,26,6,4,2,18,0,4,5,2,2,6]⟩]
private theorem frk4:FQ.allOk 14 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr3,fr56,fr4,fr57,fr8,fr9,fr10,fr11,fr58,fr59,fr16,fr60,fr61,fr62,fr63,fr64,fr65,fr42],[18,5,12,8,3,33,12,9,3,6,6,21,0,5,4,6,5,10]⟩,⟨[fr3,fr4,fr85,fr6,fr7,fr27,fr19,fr86,fr29,fr30,fr32,fr15,fr33,fr87,fr73,fr74,fr88,fr89,fr38],[36,24,30,4,12,68,60,15,44,8,16,4,36,15,0,16,56,36,30]⟩,⟨[fr3,fr4,fr85,fr6,fr7,fr27,fr19,fr86,fr29,fr13,fr32,fr15,fr33,fr90,fr73,fr74,fr88,fr89,fr38],[8,10,9,4,14,18,32,9,16,8,2,4,8,9,0,9,28,8,9]⟩,⟨[fr3,fr4,fr57,fr91,fr6,fr7,fr8,fr9,fr19,fr10,fr11,fr12,fr14,fr59,fr15,fr73,fr74,fr92,fr64],[21,21,3,3,11,6,3,4,27,21,43,4,3,5,11,0,8,16,21]⟩,⟨[fr3,fr4,fr85,fr6,fr7,fr8,fr9,fr102,fr11,fr14,fr59,fr103,fr104,fr101,fr64,fr38],[22,9,6,2,3,1,18,6,22,1,11,6,6,2,22,5]⟩,⟨[fr3,fr4,fr85,fr6,fr43,fr19,fr105,fr29,fr32,fr15,fr33,fr87,fr73,fr74,fr106,fr93,fr53,fr38],[4,5,4,2,3,2,4,8,1,2,2,4,0,1,13,14,1,4]⟩,⟨[fr3,fr4,fr85,fr7,fr43,fr105,fr29,fr32,fr33,fr87,fr106,fr93,fr107,fr34,fr38],[12,6,7,2,1,5,12,6,4,5,18,12,1,4,7]⟩,⟨[fr3,fr4,fr85,fr5,fr7,fr8,fr19,fr28,fr86,fr29,fr96,fr15,fr33,fr114,fr110,fr111,fr38,fr112],[20,28,7,7,5,6,20,10,7,60,6,20,10,7,20,0,1,18]⟩,⟨[fr3,fr4,fr85,fr7,fr27,fr19,fr28,fr86,fr29,fr30,fr15,fr33,fr87,fr110,fr111,fr88,fr38,fr35],[24,48,46,8,108,168,12,23,72,16,24,12,23,24,0,144,46,64]⟩]
private theorem frk5:FQ.allOk 17 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr3,fr57,fr6,fr8,fr97,fr9,fr19,fr98,fr11,fr12,fr14,fr15,fr16,fr99,fr73,fr74,fr100,fr101,fr38],[8,3,4,2,3,10,8,3,24,1,2,8,4,3,0,2,12,8,13]⟩,⟨[fr3,fr57,fr5,fr8,fr97,fr9,fr19,fr98,fr11,fr12,fr14,fr15,fr16,fr99,fr110,fr111,fr100,fr101,fr38],[8,3,2,2,3,10,8,3,24,1,2,8,4,3,4,0,12,8,13]⟩,⟨[fr3,fr4,fr57,fr5,fr8,fr97,fr19,fr98,fr11,fr12,fr14,fr15,fr16,fr99,fr110,fr111,fr126,fr101,fr38],[8,12,3,2,2,3,8,3,24,1,2,8,4,3,4,0,10,8,1]⟩,⟨[fr3,fr4,fr57,fr91,fr5,fr7,fr8,fr9,fr98,fr11,fr12,fr58,fr59,fr16,fr129,fr60,fr110,fr111],[16,9,1,1,6,7,1,30,2,8,2,1,7,8,2,12,24,0]⟩]
private theorem frk6:FQ.allOk 18 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr115,fr116],[1,1]⟩]
private theorem frk7:FQ.allOk 1 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr117,fr118,fr119,fr120,fr121,fr122,fr123,fr124,fr125],[4,3,1,1,4,0,4,4,4]⟩]
private theorem frk8:FQ.allOk 9 frc8=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
set_option maxRecDepth 9000
set_option maxHeartbeats 4200000 in
theorem companionFrame53_16 {k l s a d o Z i b t R H T v g e m C V:ℤ}
  (a9:0 ≤ i)
  (c:0 ≤ i-b)
  (A:0 ≤ -i+e)
  (a5:0≤1-e)
  (b0:0≤H)
  (b1:0≤1-i-H)
  (b2:0 ≤ -2*d+o)
  (L:0≤1+2*d-o)
  (I:0≤g)
  (B:0 ≤ -a-2*d+3*o+i)
  (E:0≤Z)
  (S:0≤2*o+4*g-m)
  (n:0≤k+2*i-m)
  (x:0≤t)
  (u:0≤k+3*i+T)
  (a0:0≤1+4*R-e+C)
  (P:0≤1+4*T+C)
  (f:0 ≤ -l+2*s-o)
  (M:0≤2*a+2*i+4*R+m)
  (O:0≤k+2*i)
  (b3:0≤1+2*d+i)
  (a7:0≤a+i+2*R+m)
  (N:0≤15*k-20*s+3*a+6*d+2*o-Z+50*i-2*b)
  (a8:0≤k-2*s+a+2*d-Z+6*i-2*b+4*t+2*v)
  (y:0≤7*k-4*l-2*s+2*a+4*d-3*o+25*i-3*b+4*t+2*v)
  (z:0≤1+t+v-g)
  (p:0≤2-R-T+2*V)
  (h:0≤a+3*i-C∨0≤4*i-e+4*m-C∨0≤2*a+2*d-3*o+2*i+2*m-C)
  (D:0 ≤ -l+2*i∨0 ≤ -l-o+2*i-2*g+2*m)
  (Q:0≤2*o+4*g-3*m∨0≤a-o+i+2*R-2*g+m∧0 ≤ -a+o-i-2*R+2*g-m)
  (r:0 ≤ -e∨0 ≤ -g∧0≤2*d-o∨0 ≤ -1+g∧0 ≤ -1-2*d+o)
  (F:0 ≤ -b∨0 ≤ -m∨0 ≤ -1+k+2*i-m)
  (q:0 ≤ -s∨0 ≤ -s-t-R∨0 ≤ -s-T-g)
  (J:0≤2*a+2*d-2*o+2*R+2*g∨0≤2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
  (j:0 ≤ -2+T-V∨0 ≤ -T+V)
  (w:0 ≤ -i∨0 ≤ -1+i)
  (K:0 ≤ -1-d∨0≤d)
  (a1:0 ≤ -1-o∨0≤o)
  (a6:0 ≤ -v∨0 ≤ -2+v)
  (a2:0 ≤ -o∨0 ≤ -1+o)
  (U:0 ≤ -1-i-R∨0 ≤ i+R)
  (a3:0≤d-o∨0 ≤ -1-d+o)
  (G:0 ≤ -1+t-g∨0 ≤ -1-t+g∨0≤t+v-g)
  (W:0≤2-R+T∨0 ≤ -6+R-T∨0 ≤ -R-T+2*V)
  (a4:0≤1-s∨0 ≤ -2+s) :
  0≤5*k-3*l+a+2*d-2*o+18*i-2*b+2*t+v+V:=by
 by_contra! hneg
 have hc:5*k-3*l+a+2*d-2*o+18*i-2*b+2*t+v+V ≤ -1:=by clear * - hneg; omega
 rcases w with w|w
 ·rcases K with K|K
  ·exact FQ.f2 frk0 0 ⟨b3,w,K,trivial⟩
  {rcases j with j|j;{rcases G with G|G|G;{exact FQ.f16 frk1 0 ⟨hc,c,L,I,B,E,n,u,f,M,O,N,z,p,j,w,G,trivial⟩};{exact FQ.f16 frk1 1 ⟨hc,c,L,B,E,n,x,u,f,M,O,N,z,p,j,w,G,trivial⟩};{exact FQ.f16 frk1 2 ⟨hc,c,L,I,B,E,n,x,u,f,M,O,N,p,j,w,G,trivial⟩}};{rcases D with D|D;{exact FQ.f12 frk2 0 ⟨hc,c,u,f,O,y,D,j,trivial⟩};{rcases a2 with a2|a2;{exact FQ.f15 frk3 0 ⟨hc,c,B,E,n,u,f,M,N,y,p,j,w,K,a2,trivial⟩};{rcases a3 with a3|a3;{exact FQ.f2 frk0 1 ⟨b2,a2,a3,trivial⟩};{rcases Q with Q|Q;{exact FQ.f14 frk4 0 ⟨hc,c,I,n,u,f,y,D,Q,j,K,a3,trivial⟩};{rcases J with J|J;{rcases G with G|G|G;{exact FQ.f14 frk4 1 ⟨hc,c,S,n,u,z,D,Q.1,Q.2,J,j,G,trivial⟩};{rcases a6 with a6|a6;{rcases W with W|W|W;{exact FQ.f15 frk3 1 ⟨hc,c,L,B,n,x,f,y,p,D,Q.1,Q.2,G,W,trivial⟩};{exact FQ.f14 frk4 2 ⟨hc,c,S,n,u,z,p,D,Q.1,Q.2,J,a6,W,trivial⟩};{exact FQ.f15 frk3 2 ⟨hc,c,L,B,n,x,u,f,y,z,D,Q.1,Q.2,J,G,W,trivial⟩}};{exact FQ.f15 frk3 3 ⟨hc,c,L,S,n,x,u,f,y,p,D,J,a6,trivial⟩}};{exact FQ.f14 frk4 3 ⟨hc,c,S,n,x,u,p,D,Q.1,Q.2,J,j,K,G,trivial⟩}};{exact FQ.f17 frk5 0 ⟨hc,a9,c,A,E,n,u,f,a8,y,p,D,Q.1,Q.2,J,j,a2,a3,trivial⟩}}}}}}}
 ·rcases a1 with a1|a1
  ·exact FQ.f16 frk1 3 ⟨hc,c,b0,b1,L,B,E,n,u,f,a7,N,y,p,a1,trivial⟩
  ·rcases K with K|K
   ·exact FQ.f2 frk0 2 ⟨L,K,a1,trivial⟩
   ·rcases r with r|r|r
    ·exact FQ.f2 frk0 3 ⟨A,r,w,trivial⟩
    {rcases q with q|q|q;{exact FQ.f15 frk3 4 ⟨hc,c,I,n,x,u,f,O,a7,y,z,p,r.1,r.2,q,w,a1,trivial⟩};{rcases j with j|j;{rcases h with h|h|h;{exact FQ.f16 frk1 4 ⟨hc,c,A,I,B,x,a0,f,O,y,z,p,h,r.1,r.2,q,j,w,trivial⟩};{exact FQ.f17 frk5 1 ⟨hc,c,A,I,B,n,x,a0,f,M,y,z,p,h,r.1,r.2,q,j,w,trivial⟩};{exact FQ.f17 frk5 2 ⟨hc,c,A,I,B,n,x,a0,f,O,y,z,p,h,r.1,r.2,q,j,w,trivial⟩}};{exact FQ.f17 frk5 3 ⟨hc,c,A,a5,I,B,E,n,x,u,f,M,N,y,z,r.1,r.2,q,j,trivial⟩}};{rcases j with j|j;{exact FQ.f15 frk3 5 ⟨hc,c,I,B,n,x,u,f,M,O,z,p,r.1,r.2,q,j,trivial⟩};{rcases h with h|h|h;{exact FQ.f16 frk1 5 ⟨hc,c,A,a5,I,B,E,u,P,f,N,y,h,r.1,r.2,q,j,trivial⟩};{rcases F with F|F|F;{exact FQ.f18 frk6 0 ⟨hc,A,I,E,S,n,x,P,f,M,N,z,p,h,r.1,r.2,F,q,w,trivial⟩};{exact FQ.f17 frk5 4 ⟨hc,c,A,I,B,E,n,P,f,N,y,h,F,q,j,w,trivial⟩};{rcases J with J|J;{exact FQ.f17 frk5 5 ⟨hc,c,A,I,S,x,P,f,y,z,p,h,r.1,r.2,F,q,J,w,trivial⟩};{exact FQ.f17 frk5 6 ⟨hc,c,A,B,S,P,f,y,p,h,F,q,J,j,w,trivial⟩}}};{exact FQ.f15 frk3 6 ⟨hc,c,I,B,n,u,P,f,y,h,r.1,r.2,q,j,trivial⟩}}}}
    {rcases U with U|U;{rcases a4 with a4|a4;{exact FQ.f15 frk3 7 ⟨hc,c,n,x,u,f,M,O,z,p,r.1,r.2,w,K,U,a4,trivial⟩};{rcases h with h|h|h;{exact FQ.f17 frk5 7 ⟨hc,c,A,L,B,E,x,u,a0,f,N,z,p,h,r.1,r.2,w,U,trivial⟩};{rcases q with q|q|q;{exact FQ.f1 frk7 0 ⟨q,a4,trivial⟩};{exact FQ.f17 frk5 8 ⟨hc,c,A,B,n,x,u,a0,f,M,z,p,h,r.1,r.2,q,w,K,trivial⟩};{rcases F with F|F|F;{exact FQ.f18 frk6 1 ⟨hc,A,L,E,S,n,x,P,f,M,N,z,p,h,r.1,r.2,F,q,w,trivial⟩};{exact FQ.f9 frk8 0 ⟨A,a5,P,h,r.1,r.2,F,q,a4,trivial⟩};{exact FQ.f18 frk6 2 ⟨hc,c,A,L,E,S,x,P,f,M,N,z,p,h,r.1,r.2,F,q,w,trivial⟩}}};{rcases D with D|D;{exact FQ.f16 frk1 6 ⟨hc,c,A,L,n,x,u,a0,O,z,p,h,D,r.1,r.2,w,U,trivial⟩};{exact FQ.f18 frk6 3 ⟨hc,c,A,a5,L,B,E,n,P,f,M,a8,y,p,h,D,r.1,r.2,trivial⟩}}}};{exact FQ.f16 frk1 7 ⟨hc,c,A,a5,E,x,u,f,O,N,y,z,p,r.1,r.2,K,U,trivial⟩}}
