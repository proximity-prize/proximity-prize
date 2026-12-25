import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ProximityPrize.SubmissionBinaryLower.FarkasCore
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.v 0) (.v 1)) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.neg (.v 1)) (.v 0)
private noncomputable def fr2:FQ.R:=.lt (.sub (.sub (.neg (.sub (.v 2) (.add (.v 3) (.mul 2 (.v 4))))) (.v 0)) (.v 5)) (.mul 2 (.v 1))
private noncomputable def fr3:FQ.R:=.eq (.sub (.sub (.sub (.add (.v 3) (.mul 2 (.v 4))) (.v 2)) (.v 0)) (.v 5)) (.mul 2 (.v 1))
private noncomputable def fr4:FQ.R:=.lt (.mul 2 (.v 1)) (.sub (.sub (.neg (.sub (.v 2) (.add (.v 3) (.mul 2 (.v 4))))) (.v 0)) (.v 5))
private noncomputable def fr5:FQ.R:=.lt (.mul 2 (.v 7)) (.sub (.sub (.add (.add (.mul 2 (.v 5)) (.v 4)) (.v 6)) (.v 2)) (.v 0))
private noncomputable def fr6:FQ.R:=.eq (.mul 2 (.v 1)) (.sub (.sub (.neg (.v 5)) (.v 0)) (.v 4))
private noncomputable def fr7:FQ.R:=.eq (.add (.v 2) (.mul 2 (.v 3))) (.add (.add (.v 5) (.mul 2 (.v 8))) (.v 6))
private noncomputable def fr8:FQ.R:=.le (.v 9) (.v 8)
private noncomputable def fr9:FQ.R:=.le (.sub (.sub (.sub (.v 3) (.v 0)) (.v 1)) (.v 9)) (.v 7)
private noncomputable def fr10:FQ.R:=.lt (.mul 2 (.v 8)) (.sub (.add (.add (.add (.mul 2 (.v 5)) (.v 2)) (.v 6)) (.v 0)) (.v 4))
private noncomputable def fr11:FQ.R:=.eq (.add (.v 2) (.mul 2 (.v 3))) (.add (.add (.v 5) (.mul 2 (.v 7))) (.v 6))
private noncomputable def fr12:FQ.R:=.le (.v 9) (.v 7)
private noncomputable def fr13:FQ.R:=.le (.sub (.sub (.sub (.add (.v 2) (.v 3)) (.v 4)) (.v 1)) (.v 9)) (.v 8)
private noncomputable def fr14:FQ.R:=.lt (.sub (.mul 2 (.v 0)) (.add (.v 1) (.mul 2 (.v 2)))) (.k 0)
private noncomputable def fr15:FQ.R:=.lt (.add (.v 1) (.mul 2 (.v 2))) (.v 0)
private noncomputable def fr16:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr17:FQ.R:=.lt (.mul 2 (.v 8)) (.add (.sub (.add (.add (.add (.mul 2 (.v 5)) (.v 2)) (.v 6)) (.v 0)) (.v 4)) (.k 2))
private noncomputable def fr18:FQ.R:=.le (.v 9) (.sub (.v 7) (.k 1))
private noncomputable def fr19:FQ.R:=.lt (.mul 2 (.v 7)) (.add (.sub (.sub (.add (.add (.mul 2 (.v 5)) (.v 4)) (.v 6)) (.v 2)) (.v 0)) (.k 2))
private noncomputable def fr20:FQ.R:=.le (.v 9) (.sub (.v 8) (.k 1))
private noncomputable def fr21:FQ.R:=.lt (.add (.add (.add (.add (.mul 5 (.v 8)) (.mul 2 (.v 5))) (.mul 6 (.v 9))) (.mul 22 (.v 0))) (.v 4)) (.add (.add (.mul 5 (.v 6)) (.mul 2 (.v 2))) (.v 7))
private noncomputable def fr22:FQ.R:=.le (.add (.add (.mul 5 (.sub (.v 1) (.add (.v 2) (.mul 2 (.v 3))))) (.mul 2 (.v 2))) (.v 7)) (.add (.add (.add (.add (.mul 2 (.v 5)) (.mul 6 (.v 9))) (.mul 2 (.v 0))) (.v 4)) (.mul 5 (.sub (.mul 2 (.v 10)) (.v 1))))
private noncomputable def fr23:FQ.R:=.le (.v 6) (.add (.sub (.mul 2 (.v 1)) (.add (.v 2) (.mul 2 (.v 3)))) (.mul 2 (.v 0)))
private noncomputable def fr24:FQ.R:=.le (.sub (.mul 2 (.v 10)) (.mul 2 (.v 0))) (.v 8)
private noncomputable def fr25:FQ.R:=.lt (.mul 4 (.v 2)) (.sub (.add (.mul 2 (.v 1)) (.v 0)) (.k 3))
private noncomputable def fr26:FQ.R:=.le (.add (.v 3) (.v 4)) (.v 2)
private noncomputable def fr27:FQ.R:=.le (.sub (.v 0) (.k 1)) (.mul 2 (.v 3))
private noncomputable def fr28:FQ.R:=.le (.sub (.sub (.v 1) (.v 3)) (.k 1)) (.mul 2 (.v 4))
private noncomputable def fr29:FQ.R:=.lt (.mul 4 (.v 6)) (.sub (.sub (.add (.add (.add (.mul 2 (.v 3)) (.mul 2 (.v 1))) (.v 4)) (.v 0)) (.v 2)) (.k 3))
private noncomputable def fr30:FQ.R:=.le (.sub (.add (.mul 2 (.v 5)) (.v 1)) (.k 3)) (.mul 4 (.v 6))
private noncomputable def fr31:FQ.R:=.le (.sub (.add (.add (.add (.mul 2 (.v 3)) (.v 1)) (.v 4)) (.v 0)) (.v 2)) (.mul 2 (.v 5))
private noncomputable def fr32:FQ.R:=.lt (.k 0) (.v 4)
private noncomputable def fr33:FQ.R:=.ge (.mul 4 (.v 7)) (.sub (.sub (.add (.add (.add (.mul 2 (.v 3)) (.mul 2 (.v 1))) (.v 4)) (.v 0)) (.v 2)) (.k 3))
private noncomputable def fr34:FQ.R:=.le (.sub (.sub (.add (.add (.mul 2 (.v 3)) (.v 2)) (.v 4)) (.v 1)) (.v 0)) (.mul 2 (.v 5))
private noncomputable def fr35:FQ.R:=.lt (.add (.add (.add (.add (.v 5) (.mul 6 (.v 7))) (.v 0)) (.v 2)) (.mul 4 (.v 4))) (.add (.add (.mul 4 (.v 3)) (.mul 2 (.v 1))) (.v 6))
private noncomputable def fr36:FQ.R:=.le (.neg (.v 0)) (.v 1)
private noncomputable def fr37:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr38:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def fr39:FQ.R:=.lt (.v 4) (.k 0)
private noncomputable def fr40:FQ.R:=.lt (.mul 2 (.sub (.v 4) (.v 1))) (.sub (.v 0) (.v 2))
private noncomputable def fr41:FQ.R:=.eq (.add (.v 0) (.mul 2 (.v 1))) (.add (.add (.v 2) (.mul 2 (.v 4))) (.v 3))
private noncomputable def fr42:FQ.R:=.eq (.v 3) (.k 0)
private noncomputable def fr43:FQ.R:=.lt (.sub (.v 0) (.v 2)) (.mul 2 (.sub (.v 4) (.v 1)))
private noncomputable def fr44:FQ.R:=.lt (.mul 2 (.sub (.sub (.neg (.v 1)) (.v 3)) (.v 0))) (.sub (.v 2) (.add (.v 3) (.v 0)))
private noncomputable def fr45:FQ.R:=.eq (.mul 2 (.v 1)) (.sub (.sub (.neg (.v 3)) (.v 0)) (.v 2))
private noncomputable def fr46:FQ.R:=.lt (.sub (.v 2) (.add (.v 3) (.v 0))) (.mul 2 (.sub (.sub (.neg (.v 1)) (.v 3)) (.v 0)))
private noncomputable def fr47:FQ.R:=.lt (.add (.mul 2 (.v 1)) (.v 2)) (.v 0)
private noncomputable def fr48:FQ.R:=.eq (.v 0) (.add (.mul 2 (.v 1)) (.v 3))
private noncomputable def fr49:FQ.R:=.eq (.v 2) (.v 3)
private noncomputable def fr50:FQ.R:=.lt (.v 0) (.add (.mul 2 (.v 1)) (.v 2))
private noncomputable def fr51:FQ.R:=.lt (.add (.add (.v 1) (.mul 2 (.v 2))) (.v 3)) (.v 0)
private noncomputable def fr52:FQ.R:=.eq (.sub (.v 0) (.v 1)) (.add (.mul 2 (.v 2)) (.v 3))
private noncomputable def fr53:FQ.R:=.lt (.v 0) (.add (.add (.v 1) (.mul 2 (.v 2))) (.v 3))
private noncomputable def fr54:FQ.R:=.le (.add (.add (.mul 4 (.v 3)) (.mul 2 (.v 1))) (.v 6)) (.add (.add (.add (.v 5) (.mul 6 (.v 7))) (.v 0)) (.v 2))
private noncomputable def fr55:FQ.R:=.eq (.v 4) (.k 0)
private noncomputable def fr56:FQ.R:=.lt (.add (.add (.mul 2 (.v 2)) (.k 1)) (.v 1)) (.v 3)
private noncomputable def fr57:FQ.R:=.eq (.add (.v 3) (.v 0)) (.add (.mul 2 (.v 2)) (.v 4))
private noncomputable def fr58:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr59:FQ.R:=.lt (.mul 2 (.add (.add (.v 6) (.mul 2 (.v 9))) (.v 10))) (.add (.sub (.sub (.add (.mul 2 (.add (.mul 2 (.v 7)) (.v 8))) (.add (.mul 2 (.v 11)) (.v 5))) (.add (.mul 2 (.v 6)) (.v 8))) (.v 0)) (.mul 2 (.v 12)))
private noncomputable def fr60:FQ.R:=.ge (.mul 2 (.v 4)) (.add (.sub (.sub (.add (.mul 2 (.v 3)) (.v 2)) (.v 1)) (.v 0)) (.mul 2 (.v 12)))
private noncomputable def fr61:FQ.R:=.eq (.v 1) (.add (.mul 2 (.v 6)) (.v 8))
private noncomputable def fr62:FQ.R:=.eq (.v 3) (.add (.mul 2 (.v 7)) (.v 8))
private noncomputable def fr63:FQ.R:=.eq (.v 2) (.add (.mul 2 (.v 11)) (.v 5))
private noncomputable def fr64:FQ.R:=.eq (.v 4) (.add (.add (.v 6) (.mul 2 (.v 9))) (.v 10))
private noncomputable def fr65:FQ.R:=.lt (.mul 2 (.add (.add (.v 6) (.mul 2 (.v 7))) (.v 10))) (.add (.sub (.add (.add (.mul 2 (.add (.mul 2 (.v 8)) (.v 9))) (.add (.mul 2 (.v 6)) (.v 9))) (.v 0)) (.add (.mul 2 (.v 11)) (.v 5))) (.mul 2 (.v 12)))
private noncomputable def fr66:FQ.R:=.ge (.mul 2 (.v 4)) (.add (.sub (.add (.add (.mul 2 (.v 3)) (.v 1)) (.v 0)) (.v 2)) (.mul 2 (.v 12)))
private noncomputable def fr67:FQ.R:=.eq (.v 1) (.add (.mul 2 (.v 6)) (.v 9))
private noncomputable def fr68:FQ.R:=.eq (.v 3) (.add (.mul 2 (.v 8)) (.v 9))
private noncomputable def fr69:FQ.R:=.eq (.v 4) (.add (.add (.v 6) (.mul 2 (.v 7))) (.v 10))
private noncomputable def fr70:FQ.R:=.le (.add (.add (.mul 4 (.add (.mul 2 (.v 8)) (.v 9))) (.mul 2 (.add (.mul 2 (.v 7)) (.v 9)))) (.v 5)) (.add (.add (.add (.add (.add (.v 7) (.mul 2 (.v 10))) (.v 11)) (.mul 6 (.v 6))) (.v 0)) (.add (.mul 2 (.v 12)) (.v 5)))
private noncomputable def fr71:FQ.R:=.gt (.add (.add (.mul 4 (.v 3)) (.mul 2 (.v 1))) (.v 5)) (.add (.add (.add (.v 4) (.mul 6 (.v 6))) (.v 0)) (.v 2))
private noncomputable def fr72:FQ.R:=.eq (.v 1) (.add (.mul 2 (.v 7)) (.v 9))
private noncomputable def fr73:FQ.R:=.eq (.v 2) (.add (.mul 2 (.v 12)) (.v 5))
private noncomputable def fr74:FQ.R:=.eq (.v 4) (.add (.add (.v 7) (.mul 2 (.v 10))) (.v 11))
private noncomputable def fr75:FQ.R:=.lt (.add (.mul 2 (.v 2)) (.v 3)) (.neg (.v 0))
private noncomputable def fr76:FQ.R:=.eq (.v 1) (.add (.mul 2 (.v 2)) (.v 3))
private noncomputable def fr77:FQ.R:=.lt (.add (.mul 2 (.v 2)) (.v 1)) (.k 0)
private noncomputable def fr78:FQ.R:=.eq (.v 0) (.add (.mul 2 (.v 2)) (.v 1))
private noncomputable def fr79:FQ.R:=.le (.add (.mul 2 (.v 1)) (.v 2)) (.k 0)
private noncomputable def fr80:FQ.R:=.lt (.k 0) (.v 0)
private noncomputable def fr81:FQ.R:=.eq (.v 0) (.add (.mul 2 (.v 1)) (.v 2))
private noncomputable def fr82:FQ.R:=.lt (.add (.add (.v 1) (.mul 2 (.v 2))) (.v 3)) (.k 0)
private noncomputable def fr83:FQ.R:=.eq (.v 0) (.add (.add (.v 1) (.mul 2 (.v 2))) (.v 3))
private noncomputable def fr84:FQ.R:=.lt (.add (.add (.v 1) (.mul 2 (.v 2))) (.v 3)) (.v 1)
private noncomputable def fr85:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr86:FQ.R:=.lt (.add (.add (.mul 2 (.add (.mul 2 (.v 4)) (.v 5))) (.k 1)) (.v 0)) (.add (.mul 2 (.v 6)) (.v 3))
private noncomputable def fr87:FQ.R:=.le (.v 2) (.add (.add (.mul 2 (.v 1)) (.k 1)) (.v 0))
private noncomputable def fr88:FQ.R:=.eq (.v 1) (.add (.mul 2 (.v 4)) (.v 5))
private noncomputable def fr89:FQ.R:=.eq (.v 2) (.add (.mul 2 (.v 6)) (.v 3))
private noncomputable def fr90:FQ.R:=.lt (.mul 2 (.v 5)) (.add (.sub (.sub (.add (.mul 2 (.v 3)) (.v 2)) (.v 1)) (.v 0)) (.mul 2 (.k 1)))
private noncomputable def fr91:FQ.R:=.le (.add (.sub (.sub (.add (.add (.mul 2 (.v 3)) (.v 2)) (.v 4)) (.v 1)) (.v 0)) (.k 2)) (.mul 2 (.v 5))
private noncomputable def fr92:FQ.R:=.lt (.mul 2 (.v 5)) (.add (.sub (.add (.add (.mul 2 (.v 3)) (.v 1)) (.v 0)) (.v 2)) (.mul 2 (.k 1)))
private noncomputable def fr93:FQ.R:=.le (.add (.sub (.add (.add (.add (.mul 2 (.v 3)) (.v 1)) (.v 4)) (.v 0)) (.v 2)) (.k 2)) (.mul 2 (.v 5))
private noncomputable def fr94:FQ.R:=.lt (.v 3) (.add (.mul 2 (.v 2)) (.v 1))
private noncomputable def fr95:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 0)
private noncomputable def fr96:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr97:FQ.R:=.lt (.mul 2 (.v 5)) (.add (.sub (.sub (.add (.mul 2 (.v 3)) (.v 2)) (.v 1)) (.v 0)) (.mul 2 (.k 0)))
private noncomputable def fr98:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr99:FQ.R:=.lt (.v 0) (.k 0)
private noncomputable def fr100:FQ.R:=.lt (.mul 2 (.v 5)) (.add (.sub (.add (.add (.mul 2 (.v 3)) (.v 1)) (.v 0)) (.v 2)) (.mul 2 (.k 0)))
private noncomputable def fr101:FQ.R:=.lt (.sub (.v 0) (.v 9)) (.v 3)
private noncomputable def fr102:FQ.R:=.le (.v 6) (.add (.v 8) (.mul 2 (.v 2)))
private noncomputable def fr103:FQ.R:=.eq (.add (.v 1) (.mul 2 (.v 2))) (.add (.add (.v 4) (.mul 2 (.v 7))) (.v 5))
private noncomputable def fr104:FQ.R:=.le (.sub (.sub (.add (.add (.mul 2 (.v 4)) (.v 3)) (.v 5)) (.v 1)) (.v 0)) (.mul 2 (.v 6))
private noncomputable def fr105:FQ.R:=.eq (.v 5) (.k 0)
private noncomputable def fr106:FQ.R:=.eq (.v 7) (.k 0)
private noncomputable def fr107:FQ.R:=.eq (.v 1) (.add (.mul 2 (.v 8)) (.v 9))
private noncomputable def fr108:FQ.R:=.lt (.v 3) (.add (.add (.mul 2 (.v 1)) (.v 0)) (.v 9))
private noncomputable def fr109:FQ.R:=.le (.v 7) (.add (.v 8) (.mul 2 (.v 2)))
private noncomputable def fr110:FQ.R:=.eq (.add (.v 1) (.mul 2 (.v 2))) (.add (.add (.v 4) (.mul 2 (.v 6))) (.v 5))
private noncomputable def fr111:FQ.R:=.le (.sub (.add (.add (.add (.mul 2 (.v 4)) (.v 1)) (.v 5)) (.v 0)) (.v 3)) (.mul 2 (.v 7))
private noncomputable def fr112:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fr113:FQ.R:=.lt (.sub (.add (.add (.add (.add (.mul 4 (.v 8)) (.v 5)) (.mul 6 (.v 9))) (.mul 18 (.v 0))) (.v 4)) (.v 11)) (.add (.add (.mul 4 (.v 6)) (.mul 2 (.v 2))) (.v 7))
private noncomputable def fr114:FQ.R:=.le (.add (.add (.mul 4 (.sub (.v 1) (.add (.v 2) (.mul 2 (.v 3))))) (.mul 2 (.v 2))) (.v 7)) (.add (.add (.add (.add (.v 5) (.mul 6 (.v 9))) (.v 0)) (.v 4)) (.mul 4 (.sub (.mul 2 (.v 10)) (.v 1))))
private noncomputable def fr115:FQ.R:=.le (.v 11) (.v 0)
private noncomputable def fr116:FQ.R:=.lt (.sub (.add (.add (.add (.add (.mul 5 (.v 8)) (.mul 2 (.v 5))) (.mul 6 (.v 9))) (.mul 22 (.v 0))) (.v 4)) (.v 11)) (.add (.add (.mul 5 (.v 6)) (.mul 2 (.v 2))) (.v 7))
private noncomputable def fr117:FQ.R:=.le (.add (.add (.mul 5 (.sub (.v 1) (.add (.v 2) (.mul 2 (.v 3))))) (.mul 2 (.v 2))) (.v 7)) (.sub (.add (.add (.add (.add (.mul 2 (.v 5)) (.mul 6 (.v 9))) (.mul 2 (.v 0))) (.v 4)) (.mul 5 (.sub (.mul 2 (.v 10)) (.v 1)))) (.v 11))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩]
private theorem frk0:FQ.allOk 2 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr2,fr3],[1,(-1)]⟩,⟨[fr4,fr3],[1,1]⟩,⟨[fr2,fr3],[1,(-1)]⟩,⟨[fr4,fr3],[1,1]⟩,⟨[fr90,fr91,fr55],[1,1,(-1)]⟩,⟨[fr92,fr93,fr55],[1,1,(-1)]⟩,⟨[fr97,fr34,fr55],[1,1,(-1)]⟩,⟨[fr92,fr93,fr55],[1,1,(-1)]⟩,⟨[fr90,fr91,fr55],[1,1,(-1)]⟩,⟨[fr100,fr31,fr55],[1,1,(-1)]⟩,⟨[fr97,fr34,fr55],[1,1,(-1)]⟩,⟨[fr100,fr31,fr55],[1,1,(-1)]⟩,⟨[fr97,fr34,fr55],[1,1,(-1)]⟩,⟨[fr100,fr31,fr55],[1,1,(-1)]⟩,⟨[fr2,fr3],[1,(-1)]⟩,⟨[fr4,fr3],[1,1]⟩]
private theorem frk1:FQ.allOk 6 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr5,fr6,fr7,fr8,fr9],[1,1,(-1),2,2]⟩,⟨[fr10,fr6,fr11,fr12,fr13],[1,1,(-1),2,2]⟩,⟨[fr17,fr6,fr11,fr18,fr13],[1,1,(-1),2,2]⟩,⟨[fr19,fr6,fr7,fr20,fr9],[1,1,(-1),2,2]⟩,⟨[fr5,fr6,fr7,fr8,fr9],[1,1,(-1),2,2]⟩,⟨[fr10,fr6,fr11,fr12,fr13],[1,1,(-1),2,2]⟩,⟨[fr17,fr6,fr11,fr18,fr13],[1,1,(-1),2,2]⟩,⟨[fr19,fr6,fr7,fr20,fr9],[1,1,(-1),2,2]⟩,⟨[fr101,fr102,fr103,fr104,fr105,fr106,fr107],[1,2,2,1,1,4,(-1)]⟩,⟨[fr108,fr109,fr110,fr111,fr105,fr112,fr107],[1,2,2,1,1,4,(-1)]⟩,⟨[fr5,fr6,fr7,fr8,fr9],[1,1,(-1),2,2]⟩,⟨[fr10,fr6,fr11,fr12,fr13],[1,1,(-1),2,2]⟩,⟨[fr17,fr6,fr11,fr18,fr13],[1,1,(-1),2,2]⟩,⟨[fr19,fr6,fr7,fr20,fr9],[1,1,(-1),2,2]⟩]
private theorem frk2:FQ.allOk 10 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr14,fr15,fr16],[1,1,1]⟩,⟨[fr14,fr15,fr16],[1,1,1]⟩,⟨[fr77,fr16,fr78],[1,1,1]⟩,⟨[fr79,fr80,fr81],[1,1,1]⟩,⟨[fr14,fr15,fr16],[1,1,1]⟩]
private theorem frk3:FQ.allOk 3 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr21,fr22,fr23,fr24],[1,1,5,5]⟩]
private theorem frk4:FQ.allOk 11 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr25,fr26,fr27,fr28],[1,4,1,2]⟩,⟨[fr40,fr41,fr42],[1,1,1]⟩,⟨[fr43,fr41,fr42],[1,(-1),(-1)]⟩,⟨[fr56,fr57,fr58,fr1],[1,1,1,1]⟩,⟨[fr94,fr1,fr95,fr57,fr96],[1,0,1,(-1),1]⟩,⟨[fr94,fr1,fr95,fr57,fr96],[1,0,1,(-1),1]⟩]
private theorem frk5:FQ.allOk 5 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr29,fr30,fr31],[1,1,1]⟩,⟨[fr86,fr87,fr88,fr89],[1,1,2,(-1)]⟩]
private theorem frk6:FQ.allOk 7 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr32,fr33,fr34,fr35,fr36,fr16,fr37,fr38],[0,3,1,2,1,3,2,(-12)]⟩,⟨[fr39,fr33,fr34,fr35,fr36,fr16,fr37,fr38],[0,3,1,2,1,3,2,(-12)]⟩,⟨[fr54,fr35,fr55],[1,1,(-4)]⟩]
private theorem frk7:FQ.allOk 8 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr44,fr45],[1,1]⟩,⟨[fr46,fr45],[1,(-1)]⟩,⟨[fr47,fr48,fr49],[1,1,(-1)]⟩,⟨[fr50,fr48,fr49],[1,(-1),1]⟩,⟨[fr51,fr52],[1,1]⟩,⟨[fr53,fr52],[1,(-1)]⟩,⟨[fr51,fr52],[1,1]⟩,⟨[fr53,fr52],[1,(-1)]⟩,⟨[fr75,fr36,fr76],[1,1,1]⟩,⟨[fr82,fr16,fr83],[1,1,1]⟩,⟨[fr84,fr85,fr83],[1,1,1]⟩,⟨[fr84,fr85,fr83],[1,1,1]⟩]
private theorem frk8:FQ.allOk 4 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr59,fr60,fr61,fr62,fr63,fr64],[1,1,1,(-2),(-1),2]⟩,⟨[fr65,fr66,fr67,fr68,fr63,fr69],[1,1,(-1),(-2),1,2]⟩,⟨[fr70,fr71,fr72,fr68,fr73,fr74],[1,1,2,4,(-1),(-1)]⟩]
private theorem frk9:FQ.allOk 13 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr80,fr16,fr98],[1,0,1]⟩,⟨[fr99,fr16,fr98],[1,1,0]⟩,⟨[fr80,fr16,fr98],[1,0,1]⟩,⟨[fr99,fr16,fr98],[1,1,0]⟩]
private theorem frk10:FQ.allOk 1 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr113,fr114,fr23,fr24,fr115],[1,1,4,4,1]⟩,⟨[fr116,fr117,fr23,fr24],[1,1,5,5]⟩]
private theorem frk11:FQ.allOk 12 frc11=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
set_option linter.all false

set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower.FirstDiscriminant6430
section
set_option maxHeartbeats 350000
set_option maxRecDepth 4600
private theorem penalty_bound_311 (x h:ℤ) (hx:0≤x) (hh:0≤h) :
  (max 0 (x-h)+1)/2≤x:=by
 rcases le_total 0 (x-h) with h₁ | h₁
 ·rw[max_eq_right h₁]; omega
 ·rw[max_eq_left h₁]; omega
theorem first_six6441 (i o g a h y m k P Q C loss R:ℤ)
  (site:i=0∨i=1)
  (orders : -i≤o∧0≤g∧0≤a ∧ -i≤h ∧
   a+h=2*o+y∧0≤y∧y≤1)
  (plane:let th:=o+2*g
       0 ≤ m∧m≤2*th∧2*((m+1)/2)-2*i≤k ∧
        loss ≤ max 0 (2*m-th)+2*i)
  (payers:0≤P∧o/2≤P∧o/2≤Q ∧
   o/2+(P-o/2)/2≤C∧o/2+(Q-o/2)/2≤C)
  (oddMin:min P Q≤o/2+2*g)
  (pole:let th:=o+2*g
      let e:=(m+1)/2
      th < m → th-m-i-a=2*R ∧
       g-i-R-(max 0 (th-e-h-i)+1)/2≤P ∧
       o+g-a-R-(max 0 (th-e-a)+1)/2≤Q)
  (neg:o = -1 → a=0 → k= -2 → loss=2 → False)
  (pos:i=0 → o=1 → a≤1 → k=0 → loss=0 → False) :
  5*loss+2*o+a%2≤5*k+2*P+6*C+22*i+a:=by
 dsimp only at plane pole
 rcases orders with ⟨ho,hg,ha,hh,hah,hy,hy'⟩
 rcases plane with ⟨hm,hm',hk,hl⟩
 rcases payers with ⟨hp,hp',hq,hcp,hcq⟩
 by_cases deep:o+2*g < m
 ·let sig:=m-(o+2*g)
  let x:=o+2*g-(m+1)/2
  let e:=2*((m+1)/2)-m
  obtain ⟨hr,hb,hw⟩:=pole deep
  have hx:0≤x:=by dsimp[x]; clear * - hm hm'; omega
  have he:e=0∨e=1:=by dsimp[e]; clear * - m; omega
  have hB:=penalty_bound_311 x (h+i) hx (by exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 0 ⟨ζ,hh,trivial⟩)
  rw[show x-(h+i)=x-h-i by ring] at hB
  have hA:=penalty_bound_311 x a hx ha
  change g-i-R-(max 0 (x-h-i)+1)/2≤P at hb
  change o+g-a-R-(max 0 (x-a)+1)/2≤Q at hw
  have ht:o+2*g=sig+2*x+e:=by dsimp[x,sig,e]; ring
  have hr':2*R = -sig-i-a:=by dsimp[sig]; exact Int.le_antisymm (Int.not_lt.mp fun ζ=>FQ.f6 frk1 0 ⟨ζ,hr,trivial⟩) (Int.not_lt.mp fun ζ=>FQ.f6 frk1 1 ⟨ζ,hr,trivial⟩)
  have hP:2*sig+a+e-o-i≤2*P:=by exact Int.not_lt.mp fun ζ=>FQ.f10 frk2 0 ⟨ζ,hr',ht,hB,hb,trivial⟩
  have hQ:2*sig+o+e+i-a≤2*Q:=by exact Int.not_lt.mp fun ζ=>FQ.f10 frk2 1 ⟨ζ,hr',ht,hA,hw,trivial⟩
  have hpos:0≤2*m-(o+2*g):=by exact Int.not_lt.mp fun ζ=>FQ.f3 frk3 0 ⟨ζ,deep,hm,trivial⟩
  rw[max_eq_right hpos] at hl
  have extra:0<a → 0<x → 2*sig+o+e+i-a+2≤2*Q:=by
   intro ap xp
   have hpa:(max 0 (x-a)+1)/2≤x-1:=by clear * - ap xp; omega
   exact Int.not_lt.mp fun ζ=>FQ.f10 frk2 2 ⟨ζ,hr',ht,hpa,hw,trivial⟩
  have hs:0<sig:=by clear * - deep sig; unfold sig; omega
  have core:5*sig+2*o+a%2≤2*P+6*C+2*i+a+5*e:=by
   have moreP:0<h+i → 0<x → 2*sig+a+e-o-i+2≤2*P:=by
    intro ap xp
    have hpb:(max 0 (x-h-i)+1)/2≤x-1:=by clear * - ap xp; omega
    exact Int.not_lt.mp fun ζ=>FQ.f10 frk2 3 ⟨ζ,hr',ht,hpb,hb,trivial⟩
   have hcap:4*C≥2*sig+2*o+e+i-a-3:=by clear * - hcq hQ; omega
   by_contra bad
   have small:a+15*e+5*i<9+2*(a%2):=by clear * - hcap bad hP; omega
   have e0:e=0:=by clear * - small hs ha he site; omega
   have os:o%2=sig%2:=by clear * - ht e0; omega
   have ap:a%2=(sig+i)%2:=by clear * - hr'; omega
   let c:ℤ:=o%2
   let A:ℤ:=(a-i-c)/2
   have hc:c=0∨c=1:=by clear * - c; unfold c; omega
   have form:a=2*A+i+c:=by unfold A c; clear * - os ap; omega
   have cp:2*P≥2*sig+2*A-2*(o/2):=by unfold c at form; clear * - hP form e0; omega
   have cv:2*C≥sig-c+2*(o/2)+2*((c-A)/2):=by
    unfold c at *; clear * - form hcq hQ os e0; omega
   have test:4*A+3*i-4*c-a%2+6*((c-A)/2)<0:=by
    unfold c at *; clear * - bad e0 cp form cv; omega
   have posA:a>0∧A≥0:=by clear * - form test hc site ha; omega
   by_cases xp:0< x
   ·have tmp:=extra posA.1 xp
    have cv2:2*C≥sig-c+2*(o/2)+2*((c-A+1)/2):=by
     unfold c at *; clear * - form hcq tmp os e0; omega
    have test2:4*A+3*i-4*c-a%2+6*((c-A+1)/2)<0:=by
     unfold c at *; clear * - bad e0 cp form cv2; omega
    have specs:A=1∧a=3∧c=1∧i=0:=by clear * - form test2 hc site ha; omega
    by_cases more:0< h+i
    ·have mp:=moreP more xp
     unfold c at *; clear * - bad mp cv2 specs e0; omega
    ·unfold c at *; clear * - more specs hah hy cp hcp bad e0 os; omega
   ·have lim:a≤ i-o%2∨2*o+i+o%2≤ a:=by
     clear * - oddMin ht hP hQ e0 hx xp; omega
    rcases lim with l|l
    ·unfold c at *; clear * - l form test site ha; omega
    ·have col:2*C≥2*(o/2)+sig+o%2:=by
      unfold c at *; clear * - l cp hcp os form; omega
     unfold c at *; clear * - col cp bad e0 os form posA site; omega
  dsimp only[sig,e] at core
  exact Int.not_lt.mp fun ζ=>FQ.f11 frk4 0 ⟨ζ,core,hl,hk,trivial⟩
 ·have hc:o/2≤C:=by clear * - hcp hp'; omega
  have ab:a≤2*o+1+i:=by omega
  clear * - hp hp' hc site ho ha neg pos hm hk hl deep ab
  have bound:loss≤k+4*i:=by clear * - hk hl hm deep; omega
  by_contra bad
  have exc:(i=0∧o=1∧a≤1)∨(i=1∧o= -1∧a=0):=by
   clear * - hp hp' hc bound ho ha bad site ab
   rcases site with h|h<;>omega
  rcases exc with ⟨i0,oo,aa⟩|⟨i1,oo,aa⟩
  ·apply pos i0 oo aa
   all_goals clear * - i0 oo aa bad ha hm hk hl hp hc deep; omega
  ·apply neg oo aa
   all_goals clear * - i1 oo aa bad ha hm hk hl hp hc deep; omega
private theorem first_four_six_core (oq c sq aq ar p2 pr q2 qr C i dp dq : ℤ)
  (hpar : (i=0∧c=0∧ar=0)∨(i=0∧c=1∧ar=1)∨(i=1∧c=0∧ar=1)∨(i=1∧c=1∧ar=0))
  (hpr : pr=0∨pr=1) (hqr : qr=0∨qr=1)
  (hc1 : oq+p2≤C) (hc2 : oq+q2≤C)
  (hpB : 2*(oq+2*p2+pr) ≥ 2*(2*sq+c)+(2*aq+ar)-(2*oq+c)-i+2*dp)
  (hqB : 2*(oq+2*q2+qr) ≥ 2*(2*sq+c)+(2*oq+c)+i-(2*aq+ar)+2*dq)
  (hbad : 4*(2*sq+c)+2*(2*oq+c)+ar > (oq+2*p2+pr)+6*C+i+(2*aq+ar))
  (ho : -i≤2*oq+c) (ha : 0≤2*aq+ar) (hs : 0<2*sq+c)
  (hP0 : 0≤oq+2*p2+pr) (hPoq : oq≤oq+2*p2+pr) (hQoq : oq≤oq+2*q2+qr)
  (hab : 2*aq+ar≤2*(2*oq+c)+1+i)
  (extra : (dp=1∧dq=1∧0<2*aq+ar) ∨ (dp=0∧dq=1∧0<2*aq+ar∧2*(2*oq+c)+i≤2*aq+ar) ∨
           (dp=1∧dq=0∧2*aq+ar=0) ∨ (dp=0∧dq=0∧2*aq+ar=0∧2*(2*oq+c)+i≤2*aq+ar) ∨
           (dp=0∧dq=0∧(2*aq+ar≤i-c∨2*(2*oq+c)+i+c≤2*aq+ar))) : False := by
 rcases hpar with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
 rcases hpr with rfl|rfl <;> rcases hqr with rfl|rfl <;>
 rcases extra with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_,_⟩|⟨rfl,rfl,h|h⟩ <;> omega

theorem first_four_six6461 (i o g a h y m k P Q C loss R:ℤ)
  (site:i=0∨i=1)
  (orders : -i≤o∧0≤g∧0≤a ∧ -i≤h ∧
   a+h=2*o+y∧0≤y∧y≤1)
  (plane:let th:=o+2*g
       0 ≤ m∧m≤2*th∧2*((m+1)/2)-2*i≤k ∧
        loss ≤ max 0 (2*m-th)+2*i)
  (payers:0≤P∧o/2≤P∧o/2≤Q ∧
   o/2+(P-o/2)/2≤C∧o/2+(Q-o/2)/2≤C)
  (oddMin:min P Q≤o/2+2*g)
  (pole:let th:=o+2*g
      let e:=(m+1)/2
      th < m → th-m-i-a=2*R ∧
       g-i-R-(max 0 (th-e-h-i)+1)/2≤P ∧
       o+g-a-R-(max 0 (th-e-a)+1)/2≤Q)
  (neg:o = -1 → a=0 → k= -2 → loss=2 → False)
  (pos:i=0 → o=1 → a≤1 → k=0 → loss=0 → False)
  (b:ℤ) (allow:0≤ b∧b≤ i) (one:b=1 → o=1 → k= -2 → loss=2 → 2≤ a) :
  4*loss+2*o+a%2≤4*k+P+6*C+18*i+a-b:=by
 dsimp only at plane pole
 rcases orders with ⟨ho,hg,ha,hh,hah,hy,hy'⟩
 rcases plane with ⟨hm,hm',hk,hl⟩
 rcases payers with ⟨hp,hp',hq,hcp,hcq⟩
 by_cases deep:o+2*g < m
 ·let sig:=m-(o+2*g)
  let x:=o+2*g-(m+1)/2
  let e:=2*((m+1)/2)-m
  obtain ⟨hr,hb,hw⟩:=pole deep
  have hx:0≤x:=by dsimp[x]; clear * - hm hm'; omega
  have he:e=0∨e=1:=by dsimp[e]; clear * - m; omega
  have hB:=penalty_bound_311 x (h+i) hx (by exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 1 ⟨ζ,hh,trivial⟩)
  rw[show x-(h+i)=x-h-i by ring] at hB
  have hA:=penalty_bound_311 x a hx ha
  change g-i-R-(max 0 (x-h-i)+1)/2≤P at hb
  change o+g-a-R-(max 0 (x-a)+1)/2≤Q at hw
  have ht:o+2*g=sig+2*x+e:=by dsimp[x,sig,e]; ring
  have hr':2*R = -sig-i-a:=by dsimp[sig]; exact Int.le_antisymm (Int.not_lt.mp fun ζ=>FQ.f6 frk1 2 ⟨ζ,hr,trivial⟩) (Int.not_lt.mp fun ζ=>FQ.f6 frk1 3 ⟨ζ,hr,trivial⟩)
  have hP:2*sig+a+e-o-i≤2*P:=by exact Int.not_lt.mp fun ζ=>FQ.f10 frk2 4 ⟨ζ,hr',ht,hB,hb,trivial⟩
  have hQ:2*sig+o+e+i-a≤2*Q:=by exact Int.not_lt.mp fun ζ=>FQ.f10 frk2 5 ⟨ζ,hr',ht,hA,hw,trivial⟩
  have hpos:0≤2*m-(o+2*g):=by exact Int.not_lt.mp fun ζ=>FQ.f3 frk3 1 ⟨ζ,deep,hm,trivial⟩
  rw[max_eq_right hpos] at hl
  have extra:0<a → 0<x → 2*sig+o+e+i-a+2≤2*Q:=by
   intro ap xp
   have hpa:(max 0 (x-a)+1)/2≤x-1:=by clear * - ap xp; omega
   exact Int.not_lt.mp fun ζ=>FQ.f10 frk2 6 ⟨ζ,hr',ht,hpa,hw,trivial⟩
  have moreP:0<h+i → 0<x → 2*sig+a+e-o-i+2≤2*P:=by
   intro ap xp
   have hpb:(max 0 (x-h-i)+1)/2≤x-1:=by clear * - ap xp; omega
   exact Int.not_lt.mp fun ζ=>FQ.f10 frk2 7 ⟨ζ,hr',ht,hpb,hb,trivial⟩
  have hs:0<sig:=by clear * - deep sig; unfold sig; omega
  have core:4*sig+2*o+a%2≤P+6*C+i+a+4*e:=by
   have hcq':2*Q+o-3≤4*C:=by
    have h1:o-1≤2*(o/2):=by clear * -; omega
    have h2:Q-o/2-1≤2*((Q-o/2)/2):=by clear * -; omega
    exact Int.not_lt.mp fun ζ=>FQ.f5 frk5 0 ⟨ζ,hcq,h1,h2,trivial⟩
   have hcapQ:4*C≥2*sig+2*o+e+i-a-3:=by exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 0 ⟨ζ,hcq',hQ,trivial⟩
   by_contra bad
   have e0:e=0:=by
    rcases he with e0|e1
    · exact e0
    · have ha2 : a % 2 ≤ 1 := by clear * -; omega
      have hi0 : 0 ≤ i := by rcases site with rfl|rfl <;> norm_num
      exact Int.le_antisymm (Int.not_lt.mp fun ζ=>FQ.f8 frk7 0 ⟨ζ,hcapQ,hP,(Int.not_le.mp bad),ho,hi0,ha2,e1,trivial⟩) (Int.not_lt.mp fun ζ=>FQ.f8 frk7 1 ⟨ζ,hcapQ,hP,(Int.not_le.mp bad),ho,hi0,ha2,e1,trivial⟩)
   have os:o%2=sig%2:=Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (by
    rw[show o-sig=2*(x-g) by exact Int.le_antisymm (Int.not_lt.mp fun ζ=>FQ.f5 frk5 1 ⟨ζ,ht,e0,trivial⟩) (Int.not_lt.mp fun ζ=>FQ.f5 frk5 2 ⟨ζ,ht,e0,trivial⟩)]; exact Int.mul_emod_right 2 _)
   have ap:a%2=(sig+i)%2:=Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (by
    rw[show a-(sig+i)=2*(-R-sig-i) by exact Int.le_antisymm (Int.not_lt.mp fun ζ=>FQ.f4 frk8 0 ⟨ζ,hr',trivial⟩) (Int.not_lt.mp fun ζ=>FQ.f4 frk8 1 ⟨ζ,hr',trivial⟩)]; exact Int.mul_emod_right 2 _)
   have hpar : (i=0∧o%2=0∧a%2=0)∨(i=0∧o%2=1∧a%2=1)∨(i=1∧o%2=0∧a%2=1)∨(i=1∧o%2=1∧a%2=0) := by
    have ho2:o%2=0∨o%2=1:=by clear * -; omega
    have ha2:a%2=0∨a%2=1:=by clear * -; omega
    have hs2:sig%2=o%2:=os.symm
    rcases site with rfl|rfl
    · rw[add_zero,hs2] at ap; rcases ho2 with h1|h1 <;> [left; (right; left)] <;> exact ⟨rfl,h1,ap.trans h1⟩
    · have hsi:(sig+1)%2=1-o%2:=by
       have : (sig+1)%2=(sig%2+1)%2 := Int.add_emod sig 1 2
       rw[this,hs2]; rcases ho2 with h1|h1 <;> rw[h1] <;> decide
      rw[hsi] at ap
      rcases ho2 with h1|h1
      · right; right; left; exact ⟨rfl,h1,by rw[ap,h1]; decide⟩
      · right; right; right; exact ⟨rfl,h1,by rw[ap,h1]; decide⟩
   have hoq:o=2*(o/2)+o%2:=by clear * -; omega
   have hsig:sig=2*(sig/2)+o%2:=by have h2:sig=2*(sig/2)+sig%2:=(by clear * -; omega); exact Int.le_antisymm (Int.not_lt.mp fun ζ=>FQ.f4 frk8 2 ⟨ζ,h2,os,trivial⟩) (Int.not_lt.mp fun ζ=>FQ.f4 frk8 3 ⟨ζ,h2,os,trivial⟩)
   have haq:a=2*(a/2)+a%2:=by clear * -; omega
   have hPe:P=o/2+2*((P-o/2)/2)+(P-o/2)%2:=by have h2:P-o/2=2*((P-o/2)/2)+(P-o/2)%2:=(by clear * -; omega); exact Int.le_antisymm (Int.not_lt.mp fun ζ=>FQ.f4 frk8 4 ⟨ζ,h2,trivial⟩) (Int.not_lt.mp fun ζ=>FQ.f4 frk8 5 ⟨ζ,h2,trivial⟩)
   have hQe:Q=o/2+2*((Q-o/2)/2)+(Q-o/2)%2:=by have h2:Q-o/2=2*((Q-o/2)/2)+(Q-o/2)%2:=(by clear * -; omega); exact Int.le_antisymm (Int.not_lt.mp fun ζ=>FQ.f4 frk8 6 ⟨ζ,h2,trivial⟩) (Int.not_lt.mp fun ζ=>FQ.f4 frk8 7 ⟨ζ,h2,trivial⟩)
   have hpr:(P-o/2)%2=0∨(P-o/2)%2=1:=by clear * -; omega
   have hqr:(Q-o/2)%2=0∨(Q-o/2)%2=1:=by clear * -; omega
   have hbad':4*sig+2*o+a%2>P+6*C+i+a:=by exact Int.not_le.mp fun ζ=>FQ.f8 frk7 2 ⟨ζ,(Int.not_le.mp bad),e0,trivial⟩
   have hab:a≤2*o+1+i:=by exact Int.not_lt.mp fun ζ=>FQ.f5 frk5 3 ⟨ζ,hah,hy',hh,trivial⟩
   have apply_core (dp dq:ℤ) (hpB:2*P≥2*sig+a-o-i+2*dp) (hqB:2*Q≥2*sig+o+i-a+2*dq)
     (hextra : (dp=1∧dq=1∧0<a) ∨ (dp=0∧dq=1∧0<a∧2*o+i≤a) ∨
               (dp=1∧dq=0∧a=0) ∨ (dp=0∧dq=0∧a=0∧2*o+i≤a) ∨
               (dp=0∧dq=0∧(a≤i-o%2∨2*o+i+o%2≤a))) : False :=
    first_four_six_core (o/2) (o%2) (sig/2) (a/2) (a%2) ((P-o/2)/2) ((P-o/2)%2) ((Q-o/2)/2) ((Q-o/2)%2) C i dp dq
     hpar hpr hqr hcp hcq
     (by exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 0 ⟨ζ,hpB,hoq,hsig,haq,hPe,trivial⟩) (by exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 1 ⟨ζ,hqB,hoq,hsig,haq,hQe,trivial⟩)
     (by exact Int.not_le.mp fun ζ=>FQ.f13 frk9 2 ⟨ζ,hbad',hoq,hsig,haq,hPe,trivial⟩) (by exact Int.not_lt.mp fun ζ=>FQ.f4 frk8 8 ⟨ζ,ho,hoq,trivial⟩) (by exact Int.not_lt.mp fun ζ=>FQ.f3 frk3 2 ⟨ζ,ha,haq,trivial⟩)
     (by exact Int.not_le.mp fun ζ=>FQ.f3 frk3 3 ⟨ζ,hs,hsig,trivial⟩) (by exact Int.not_lt.mp fun ζ=>FQ.f4 frk8 9 ⟨ζ,hp,hPe,trivial⟩) (by exact Int.not_lt.mp fun ζ=>FQ.f4 frk8 10 ⟨ζ,hp',hPe,trivial⟩)
     (by exact Int.not_lt.mp fun ζ=>FQ.f4 frk8 11 ⟨ζ,hq,hQe,trivial⟩) (by exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 1 ⟨ζ,hab,hoq,haq,trivial⟩)
     (by rw[←hoq,←haq]; exact hextra)
   by_cases xp:0< x
   ·by_cases ha0:0< a
    ·have hQ2:=extra ha0 xp
     by_cases hh0:0< h+i
     ·have hP2:=moreP hh0 xp
      exact apply_core 1 1 (by exact Int.not_lt.mp fun ζ=>FQ.f6 frk1 4 ⟨ζ,hP2,e0,trivial⟩) (by exact Int.not_lt.mp fun ζ=>FQ.f6 frk1 5 ⟨ζ,hQ2,e0,trivial⟩) (Or.inl ⟨rfl,rfl,ha0⟩)
     ·have hh1:2*o+i≤a:=by exact Int.not_lt.mp fun ζ=>FQ.f5 frk5 4 ⟨ζ,hh,(Int.not_lt.mp hh0),hah,hy,trivial⟩
      exact apply_core 0 1 (by exact Int.not_lt.mp fun ζ=>FQ.f6 frk1 6 ⟨ζ,hP,e0,trivial⟩) (by exact Int.not_lt.mp fun ζ=>FQ.f6 frk1 7 ⟨ζ,hQ2,e0,trivial⟩) (Or.inr (Or.inl ⟨rfl,rfl,ha0,hh1⟩))
    ·have ha1:a=0:=by exact Int.le_antisymm (Int.not_lt.mp fun ζ=>FQ.f1 frk10 0 ⟨ζ,ha,(Int.not_lt.mp ha0),trivial⟩) (Int.not_lt.mp fun ζ=>FQ.f1 frk10 1 ⟨ζ,ha,(Int.not_lt.mp ha0),trivial⟩)
     by_cases hh0:0< h+i
     ·have hP2:=moreP hh0 xp
      exact apply_core 1 0 (by exact Int.not_lt.mp fun ζ=>FQ.f6 frk1 8 ⟨ζ,hP2,e0,trivial⟩) (by exact Int.not_lt.mp fun ζ=>FQ.f6 frk1 9 ⟨ζ,hQ,e0,trivial⟩) (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,ha1⟩)))
     ·have hh1:2*o+i≤a:=by exact Int.not_lt.mp fun ζ=>FQ.f5 frk5 5 ⟨ζ,hh,(Int.not_lt.mp hh0),hah,hy,trivial⟩
      exact apply_core 0 0 (by exact Int.not_lt.mp fun ζ=>FQ.f6 frk1 10 ⟨ζ,hP,e0,trivial⟩) (by exact Int.not_lt.mp fun ζ=>FQ.f6 frk1 11 ⟨ζ,hQ,e0,trivial⟩) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,ha1,hh1⟩))))
   ·have hx0:x=0:=by exact Int.le_antisymm (Int.not_lt.mp fun ζ=>FQ.f1 frk10 2 ⟨ζ,hx,(Int.not_lt.mp xp),trivial⟩) (Int.not_lt.mp fun ζ=>FQ.f1 frk10 3 ⟨ζ,hx,(Int.not_lt.mp xp),trivial⟩)
    have lim:a≤i-o%2∨2*o+i+o%2≤a:=by
     rcases le_total P Q with hpq|hpq
     · rw[min_eq_left hpq] at oddMin; left; exact Int.not_lt.mp fun ζ=>FQ.f10 frk2 8 ⟨ζ,oddMin,ht,hP,e0,hx0,hoq,trivial⟩
     · rw[min_eq_right hpq] at oddMin; right; exact Int.not_lt.mp fun ζ=>FQ.f10 frk2 9 ⟨ζ,oddMin,ht,hQ,e0,hx0,hoq,trivial⟩
    exact apply_core 0 0 (by exact Int.not_lt.mp fun ζ=>FQ.f6 frk1 12 ⟨ζ,hP,e0,trivial⟩) (by exact Int.not_lt.mp fun ζ=>FQ.f6 frk1 13 ⟨ζ,hQ,e0,trivial⟩) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,lim⟩))))
  dsimp only[sig,e] at core
  exact Int.not_lt.mp fun ζ=>FQ.f12 frk11 0 ⟨ζ,core,hl,hk,allow.2,trivial⟩
 ·have hc:o/2≤C:=by clear * - hcp hp'; omega
  have ab:a≤2*o+1+i:=by omega
  clear * - hp hp' hc site ho ha neg pos hm hk hl deep ab allow one
  have bound:loss≤k+4*i:=by clear * - hk hl hm deep; omega
  by_contra bad
  have exc:(i=0∧o=1∧a≤1)∨(b=1∧o=1∧a≤1)∨(i=1∧o= -1∧a=0):=by
   clear * - hp hp' hc bound ho ha bad site ab allow
   rcases site with h|h<;>omega
  rcases exc with ⟨i0,oo,aa⟩|⟨b1,oo,aa⟩|⟨i1,oo,aa⟩
  ·apply pos i0 oo aa
   all_goals clear * - i0 oo aa bad ha hm hk hl hp hc deep allow; omega
  ·have kk:k= -2∧loss=2:=by clear * - oo aa bad ha hm hk hl hp hc deep b1 allow site;omega
   have:=one b1 oo kk.1 kk.2
   omega
  ·apply neg oo aa
   all_goals clear * - i1 oo aa bad ha hm hk hl hp hc deep allow; omega
end
section
set_option maxHeartbeats 900000
set_option maxRecDepth 4600
private theorem penalty46 (x h:ℤ) (hx:0≤x) (hh:0≤h) :
  (max 0 (x-h)+1)/2≤x:=by
 rcases le_total 0 (x-h) with h₁ | h₁
 ·rw[max_eq_right h₁]; omega
 ·rw[max_eq_left h₁]; omega
theorem first_order_bonus46 (i o g a h y m k P Q C loss R:ℤ)
  (site:i=0∨i=1)
  (orders : -i≤o∧0≤g∧0≤a ∧ -i≤h ∧
   a+h=2*o+y∧0≤y∧y≤1)
  (plane:let th:=o+2*g
       0 ≤ m∧m≤2*th∧2*((m+1)/2)-2*i≤k ∧
        loss ≤ max 0 (2*m-th)+2*i)
  (payers:0≤P∧o/2≤P∧o/2≤Q ∧
   o/2+(P-o/2)/2≤C∧o/2+(Q-o/2)/2≤C)
  (oddMin:min P Q≤o/2+2*g)
  (pole:let th:=o+2*g
      let e:=(m+1)/2
      th < m → th-m-i-a=2*R ∧
       g-i-R-(max 0 (th-e-h-i)+1)/2≤P ∧
       o+g-a-R-(max 0 (th-e-a)+1)/2≤Q)
  (neg:o = -1 → a=0 → k= -2 → loss=2 → False)
  (pos:i=0 → o=1 → a≤1 → k=0 → loss=0 → False)
  (b:ℤ) (allow:0≤ b∧b≤ i) (one:b=1 → o=1 → k= -2 → loss=2 → 2≤ a) :
  5*loss+2*o+a%2≤5*k+2*P+6*C+22*i+a-b:=by
 by_cases z:b=0
 ·rw[z,sub_zero]
  exact first_six6441 i o g a h y m k P Q C loss R site orders plane payers oddMin pole neg pos
 have b1:b=1∧i=1:=by clear * - site allow z; omega
 dsimp only at plane pole
 rcases orders with ⟨ho,hg,ha,hh,hah,hy,hy'⟩
 rcases plane with ⟨hm,hm',hk,hl⟩
 rcases payers with ⟨hp,hp',hq,hcp,hcq⟩
 by_cases deep:o+2*g < m
 ·let sig:=m-(o+2*g)
  let x:=o+2*g-(m+1)/2
  let e:=2*((m+1)/2)-m
  obtain ⟨hr,hb,hw⟩:=pole deep
  have hx:0≤x:=by dsimp[x]; clear * - hm hm'; omega
  have he:e=0∨e=1:=by dsimp[e]; clear * - m; omega
  have hB:=penalty46 x (h+i) hx (by exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 2 ⟨ζ,hh,trivial⟩)
  rw[show x-(h+i)=x-h-i by ring] at hB
  have hA:=penalty46 x a hx ha
  change g-i-R-(max 0 (x-h-i)+1)/2≤P at hb
  change o+g-a-R-(max 0 (x-a)+1)/2≤Q at hw
  have ht:o+2*g=sig+2*x+e:=by dsimp[x,sig,e]; ring
  have hr':2*R = -sig-i-a:=by dsimp[sig]; exact Int.le_antisymm (Int.not_lt.mp fun ζ=>FQ.f6 frk1 14 ⟨ζ,hr,trivial⟩) (Int.not_lt.mp fun ζ=>FQ.f6 frk1 15 ⟨ζ,hr,trivial⟩)
  have hP:2*sig+a+e-o-i≤2*P:=by exact Int.not_lt.mp fun ζ=>FQ.f10 frk2 10 ⟨ζ,hr',ht,hB,hb,trivial⟩
  have hQ:2*sig+o+e+i-a≤2*Q:=by exact Int.not_lt.mp fun ζ=>FQ.f10 frk2 11 ⟨ζ,hr',ht,hA,hw,trivial⟩
  have hpos:0≤2*m-(o+2*g):=by exact Int.not_lt.mp fun ζ=>FQ.f3 frk3 4 ⟨ζ,deep,hm,trivial⟩
  rw[max_eq_right hpos] at hl
  have extra:0<a → 0<x → 2*sig+o+e+i-a+2≤2*Q:=by
   intro ap xp
   have hpa:(max 0 (x-a)+1)/2≤x-1:=by clear * - ap xp; omega
   exact Int.not_lt.mp fun ζ=>FQ.f10 frk2 12 ⟨ζ,hr',ht,hpa,hw,trivial⟩
  have hs:0<sig:=by clear * - deep sig; unfold sig; omega
  have core:5*sig+2*o+a%2≤2*P+6*C+2*i+a+5*e-b:=by
   have moreP:0<h+i → 0<x → 2*sig+a+e-o-i+2≤2*P:=by
    intro ap xp
    have hpb:(max 0 (x-h-i)+1)/2≤x-1:=by clear * - ap xp; omega
    exact Int.not_lt.mp fun ζ=>FQ.f10 frk2 13 ⟨ζ,hr',ht,hpb,hb,trivial⟩
   have hcap:4*C≥2*sig+2*o+e+i-a-3:=by clear * - hcq hQ; omega
   by_contra bad
   have small:a+15*e+3*i<9+2*(a%2):=by clear * - hcap bad hP b1; omega
   have e0:e=0:=by clear * - small hs ha he site; omega
   have os:o%2=sig%2:=by clear * - ht e0; omega
   have ap:a%2=(sig+i)%2:=by clear * - hr'; omega
   have lim:x=0 → a≤ i-o%2∨2*o+i+o%2≤ a:=by
    intro xx
    clear * - oddMin ht hP hQ e0 xx
    omega
   clear * - b1 bad lim ho hP hQ ha e0 hx os ap hs extra moreP small hcp hcq hh hah hy hy'
   by_cases xp:0< x
   ·by_cases aa:0< a
    ·have:=extra aa xp
     omega
    ·omega
   ·have qq:=lim (by omega)
    have aa:a≤2*o+1+i:=by clear * - hah hy' hh; omega
    have pair:a=1-o%2∨a=2*o+1+o%2:=by clear * - qq aa ha ap os b1; omega
    clear * - pair ho ha hs b1 bad hP hQ e0 os ap hcp hcq
    have odd:o%2=0∨o%2=1:=by omega
    rcases pair with h|h<;>rcases odd with z|z<;>omega
  dsimp only[sig,e] at core
  exact Int.not_lt.mp fun ζ=>FQ.f12 frk11 1 ⟨ζ,core,hl,hk,trivial⟩
 ·have hc:o/2≤C:=by clear * - hcp hp'; omega
  have ab:a≤2*o+1+i:=by omega
  have bound:loss≤k+4*i:=by clear * - hk hl hm deep; omega
  by_contra bad
  have exc:(o=1∧a≤1)∨(o= -1∧a=0):=by
   clear * - hp hp' hc bound ho ha bad b1 ab
   omega
  rcases exc with ⟨oo,aa⟩|⟨oo,aa⟩
  ·have kk:k= -2∧loss=2:=by clear * - oo aa bad ha hm hk hl hp hc deep b1 hg;omega
   have:=one b1.1 oo kk.1 kk.2
   omega
  ·apply neg oo aa
   all_goals clear * - b1 oo aa bad ha hm hk hl hp hc deep; omega
