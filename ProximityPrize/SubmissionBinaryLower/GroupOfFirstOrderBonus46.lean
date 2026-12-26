import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ProximityPrize.SubmissionBinaryLower.FarkasCore
section _FQCerts
set_option linter.all false
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
open ProximityPrize.SubmissionBinaryLower
private noncomputable def _fqr0:FQ.R:=.lt (.add (.v 0) (.v 1)) (.k 0)
private noncomputable def _fqr1:FQ.R:=.le (.neg (.v 1)) (.v 0)
private noncomputable def _fqr2:FQ.R:=.lt (.mul 2 (.v 0)) (.sub (.sub (.add (.add (.mul 2 (.v 1)) (.v 2)) (.v 3)) (.v 4)) (.v 5))
private noncomputable def _fqr3:FQ.R:=.eq (.mul 2 (.v 6)) (.sub (.sub (.neg (.v 1)) (.v 5)) (.v 2))
private noncomputable def _fqr4:FQ.R:=.eq (.add (.v 4) (.mul 2 (.v 7))) (.add (.add (.v 1) (.mul 2 (.v 8))) (.v 3))
private noncomputable def _fqr5:FQ.R:=.le (.v 9) (.v 8)
private noncomputable def _fqr6:FQ.R:=.le (.sub (.sub (.sub (.v 7) (.v 5)) (.v 6)) (.v 9)) (.v 0)
private noncomputable def _fqr7:FQ.R:=.lt (.mul 2 (.v 0)) (.sub (.add (.add (.add (.mul 2 (.v 1)) (.v 2)) (.v 3)) (.v 4)) (.v 5))
private noncomputable def _fqr8:FQ.R:=.eq (.mul 2 (.v 6)) (.sub (.sub (.neg (.v 1)) (.v 4)) (.v 5))
private noncomputable def _fqr9:FQ.R:=.eq (.add (.v 2) (.mul 2 (.v 7))) (.add (.add (.v 1) (.mul 2 (.v 8))) (.v 3))
private noncomputable def _fqr10:FQ.R:=.le (.sub (.sub (.sub (.add (.v 2) (.v 7)) (.v 5)) (.v 6)) (.v 9)) (.v 0)
private noncomputable def _fqr11:FQ.R:=.lt (.sub (.mul 2 (.v 0)) (.add (.v 1) (.mul 2 (.v 2)))) (.k 0)
private noncomputable def _fqr12:FQ.R:=.lt (.add (.v 1) (.mul 2 (.v 2))) (.v 0)
private noncomputable def _fqr13:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def _fqr14:FQ.R:=.lt (.mul 2 (.v 0)) (.add (.sub (.add (.add (.add (.mul 2 (.v 1)) (.v 2)) (.v 3)) (.v 4)) (.v 5)) (.k 2))
private noncomputable def _fqr15:FQ.R:=.le (.v 9) (.sub (.v 8) (.k 1))
private noncomputable def _fqr16:FQ.R:=.lt (.mul 2 (.v 0)) (.add (.sub (.sub (.add (.add (.mul 2 (.v 1)) (.v 2)) (.v 3)) (.v 4)) (.v 5)) (.k 2))
private noncomputable def _fqr17:FQ.R:=.lt (.add (.add (.add (.add (.mul 5 (.v 0)) (.mul 2 (.v 1))) (.mul 6 (.v 2))) (.mul 22 (.v 3))) (.v 4)) (.add (.add (.mul 5 (.v 5)) (.mul 2 (.v 6))) (.v 7))
private noncomputable def _fqr18:FQ.R:=.le (.add (.add (.mul 5 (.sub (.v 8) (.add (.v 6) (.mul 2 (.v 9))))) (.mul 2 (.v 6))) (.v 7)) (.add (.add (.add (.add (.mul 2 (.v 1)) (.mul 6 (.v 2))) (.mul 2 (.v 3))) (.v 4)) (.mul 5 (.sub (.mul 2 (.v 10)) (.v 8))))
private noncomputable def _fqr19:FQ.R:=.le (.v 5) (.add (.sub (.mul 2 (.v 8)) (.add (.v 6) (.mul 2 (.v 9)))) (.mul 2 (.v 3)))
private noncomputable def _fqr20:FQ.R:=.le (.sub (.mul 2 (.v 10)) (.mul 2 (.v 3))) (.v 0)
private noncomputable def _fqr21:FQ.R:=.lt (.mul 4 (.v 0)) (.sub (.add (.mul 2 (.v 1)) (.v 2)) (.k 3))
private noncomputable def _fqr22:FQ.R:=.le (.add (.v 3) (.v 4)) (.v 0)
private noncomputable def _fqr23:FQ.R:=.le (.sub (.v 2) (.k 1)) (.mul 2 (.v 3))
private noncomputable def _fqr24:FQ.R:=.le (.sub (.sub (.v 1) (.v 3)) (.k 1)) (.mul 2 (.v 4))
private noncomputable def _fqr25:FQ.R:=.lt (.mul 4 (.v 0)) (.sub (.sub (.add (.add (.add (.mul 2 (.v 1)) (.mul 2 (.v 2))) (.v 3)) (.v 4)) (.v 5)) (.k 3))
private noncomputable def _fqr26:FQ.R:=.le (.sub (.add (.mul 2 (.v 6)) (.v 2)) (.k 3)) (.mul 4 (.v 0))
private noncomputable def _fqr27:FQ.R:=.le (.sub (.add (.add (.add (.mul 2 (.v 1)) (.v 2)) (.v 3)) (.v 4)) (.v 5)) (.mul 2 (.v 6))
private noncomputable def _fqr28:FQ.R:=.ge (.mul 4 (.v 0)) (.sub (.sub (.add (.add (.add (.mul 2 (.v 1)) (.mul 2 (.v 2))) (.v 3)) (.v 4)) (.v 5)) (.k 3))
private noncomputable def _fqr29:FQ.R:=.le (.sub (.sub (.add (.add (.mul 2 (.v 1)) (.v 5)) (.v 3)) (.v 2)) (.v 4)) (.mul 2 (.v 6))
private noncomputable def _fqr30:FQ.R:=.lt (.add (.add (.add (.add (.v 6) (.mul 6 (.v 0))) (.v 4)) (.v 5)) (.mul 4 (.v 3))) (.add (.add (.mul 4 (.v 1)) (.mul 2 (.v 2))) (.v 7))
private noncomputable def _fqr31:FQ.R:=.le (.neg (.v 4)) (.v 2)
private noncomputable def _fqr32:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def _fqr33:FQ.R:=.le (.v 7) (.k 1)
private noncomputable def _fqr34:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def _fqr35:FQ.R:=.le (.add (.add (.mul 4 (.v 0)) (.mul 2 (.v 1))) (.v 2)) (.add (.add (.add (.v 3) (.mul 6 (.v 4))) (.v 5)) (.v 6))
private noncomputable def _fqr36:FQ.R:=.lt (.add (.add (.add (.add (.v 3) (.mul 6 (.v 4))) (.v 5)) (.v 6)) (.mul 4 (.v 7))) (.add (.add (.mul 4 (.v 0)) (.mul 2 (.v 1))) (.v 2))
private noncomputable def _fqr37:FQ.R:=.eq (.v 7) (.k 0)
private noncomputable def _fqr38:FQ.R:=.lt (.add (.add (.mul 2 (.v 0)) (.k 1)) (.v 1)) (.v 2)
private noncomputable def _fqr39:FQ.R:=.eq (.add (.v 2) (.v 3)) (.add (.mul 2 (.v 0)) (.v 4))
private noncomputable def _fqr40:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def _fqr41:FQ.R:=.le (.neg (.v 1)) (.v 3)
private noncomputable def _fqr42:FQ.R:=.lt (.mul 2 (.add (.add (.v 0) (.mul 2 (.v 1))) (.v 2))) (.add (.sub (.sub (.add (.mul 2 (.add (.mul 2 (.v 3)) (.v 4))) (.add (.mul 2 (.v 5)) (.v 6))) (.add (.mul 2 (.v 0)) (.v 4))) (.v 7)) (.mul 2 (.v 8)))
private noncomputable def _fqr43:FQ.R:=.ge (.mul 2 (.v 9)) (.add (.sub (.sub (.add (.mul 2 (.v 10)) (.v 11)) (.v 12)) (.v 7)) (.mul 2 (.v 8)))
private noncomputable def _fqr44:FQ.R:=.eq (.v 12) (.add (.mul 2 (.v 0)) (.v 4))
private noncomputable def _fqr45:FQ.R:=.eq (.v 10) (.add (.mul 2 (.v 3)) (.v 4))
private noncomputable def _fqr46:FQ.R:=.eq (.v 11) (.add (.mul 2 (.v 5)) (.v 6))
private noncomputable def _fqr47:FQ.R:=.eq (.v 9) (.add (.add (.v 0) (.mul 2 (.v 1))) (.v 2))
private noncomputable def _fqr48:FQ.R:=.lt (.mul 2 (.add (.add (.v 0) (.mul 2 (.v 1))) (.v 2))) (.add (.sub (.add (.add (.mul 2 (.add (.mul 2 (.v 3)) (.v 4))) (.add (.mul 2 (.v 0)) (.v 4))) (.v 5)) (.add (.mul 2 (.v 6)) (.v 7))) (.mul 2 (.v 8)))
private noncomputable def _fqr49:FQ.R:=.ge (.mul 2 (.v 9)) (.add (.sub (.add (.add (.mul 2 (.v 10)) (.v 11)) (.v 5)) (.v 12)) (.mul 2 (.v 8)))
private noncomputable def _fqr50:FQ.R:=.eq (.v 11) (.add (.mul 2 (.v 0)) (.v 4))
private noncomputable def _fqr51:FQ.R:=.eq (.v 12) (.add (.mul 2 (.v 6)) (.v 7))
private noncomputable def _fqr52:FQ.R:=.le (.add (.add (.mul 4 (.add (.mul 2 (.v 0)) (.v 1))) (.mul 2 (.add (.mul 2 (.v 2)) (.v 1)))) (.v 3)) (.add (.add (.add (.add (.add (.v 2) (.mul 2 (.v 4))) (.v 5)) (.mul 6 (.v 6))) (.v 7)) (.add (.mul 2 (.v 8)) (.v 3)))
private noncomputable def _fqr53:FQ.R:=.gt (.add (.add (.mul 4 (.v 9)) (.mul 2 (.v 10))) (.v 3)) (.add (.add (.add (.v 11) (.mul 6 (.v 6))) (.v 7)) (.v 12))
private noncomputable def _fqr54:FQ.R:=.eq (.v 10) (.add (.mul 2 (.v 2)) (.v 1))
private noncomputable def _fqr55:FQ.R:=.eq (.v 9) (.add (.mul 2 (.v 0)) (.v 1))
private noncomputable def _fqr56:FQ.R:=.eq (.v 12) (.add (.mul 2 (.v 8)) (.v 3))
private noncomputable def _fqr57:FQ.R:=.eq (.v 11) (.add (.add (.v 2) (.mul 2 (.v 4))) (.v 5))
private noncomputable def _fqr58:FQ.R:=.lt (.add (.mul 2 (.v 0)) (.v 1)) (.neg (.v 2))
private noncomputable def _fqr59:FQ.R:=.le (.neg (.v 2)) (.v 3)
private noncomputable def _fqr60:FQ.R:=.eq (.v 3) (.add (.mul 2 (.v 0)) (.v 1))
private noncomputable def _fqr61:FQ.R:=.lt (.add (.mul 2 (.v 0)) (.v 1)) (.k 0)
private noncomputable def _fqr62:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def _fqr63:FQ.R:=.eq (.v 2) (.add (.mul 2 (.v 0)) (.v 1))
private noncomputable def _fqr64:FQ.R:=.le (.add (.mul 2 (.v 0)) (.v 1)) (.k 0)
private noncomputable def _fqr65:FQ.R:=.lt (.k 0) (.v 2)
private noncomputable def _fqr66:FQ.R:=.lt (.add (.add (.v 0) (.mul 2 (.v 1))) (.v 2)) (.k 0)
private noncomputable def _fqr67:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def _fqr68:FQ.R:=.eq (.v 3) (.add (.add (.v 0) (.mul 2 (.v 1))) (.v 2))
private noncomputable def _fqr69:FQ.R:=.lt (.add (.add (.v 0) (.mul 2 (.v 1))) (.v 2)) (.v 0)
private noncomputable def _fqr70:FQ.R:=.le (.v 0) (.v 3)
private noncomputable def _fqr71:FQ.R:=.lt (.add (.add (.mul 2 (.add (.mul 2 (.v 0)) (.v 1))) (.k 1)) (.v 2)) (.add (.mul 2 (.v 3)) (.v 4))
private noncomputable def _fqr72:FQ.R:=.le (.v 5) (.add (.add (.mul 2 (.v 6)) (.k 1)) (.v 2))
private noncomputable def _fqr73:FQ.R:=.eq (.v 6) (.add (.mul 2 (.v 0)) (.v 1))
private noncomputable def _fqr74:FQ.R:=.eq (.v 5) (.add (.mul 2 (.v 3)) (.v 4))
private noncomputable def _fqr75:FQ.R:=.lt (.mul 2 (.v 0)) (.add (.sub (.sub (.add (.mul 2 (.v 1)) (.v 2)) (.v 3)) (.v 4)) (.mul 2 (.k 1)))
private noncomputable def _fqr76:FQ.R:=.le (.add (.sub (.sub (.add (.add (.mul 2 (.v 1)) (.v 2)) (.v 5)) (.v 3)) (.v 4)) (.k 2)) (.mul 2 (.v 0))
private noncomputable def _fqr77:FQ.R:=.eq (.v 5) (.k 0)
private noncomputable def _fqr78:FQ.R:=.lt (.mul 2 (.v 0)) (.add (.sub (.add (.add (.mul 2 (.v 1)) (.v 2)) (.v 3)) (.v 4)) (.mul 2 (.k 1)))
private noncomputable def _fqr79:FQ.R:=.le (.add (.sub (.add (.add (.add (.mul 2 (.v 1)) (.v 2)) (.v 5)) (.v 3)) (.v 4)) (.k 2)) (.mul 2 (.v 0))
private noncomputable def _fqr80:FQ.R:=.lt (.v 0) (.add (.mul 2 (.v 1)) (.v 2))
private noncomputable def _fqr81:FQ.R:=.le (.add (.v 3) (.v 2)) (.k 0)
private noncomputable def _fqr82:FQ.R:=.eq (.add (.v 0) (.v 3)) (.add (.mul 2 (.v 1)) (.v 4))
private noncomputable def _fqr83:FQ.R:=.lt (.mul 2 (.v 0)) (.add (.sub (.sub (.add (.mul 2 (.v 1)) (.v 2)) (.v 3)) (.v 4)) (.mul 2 (.k 0)))
private noncomputable def _fqr84:FQ.R:=.le (.sub (.sub (.add (.add (.mul 2 (.v 1)) (.v 2)) (.v 5)) (.v 3)) (.v 4)) (.mul 2 (.v 0))
private noncomputable def _fqr85:FQ.R:=.lt (.mul 2 (.v 0)) (.add (.sub (.add (.add (.mul 2 (.v 1)) (.v 2)) (.v 3)) (.v 4)) (.mul 2 (.k 0)))
private noncomputable def _fqr86:FQ.R:=.le (.sub (.add (.add (.add (.mul 2 (.v 1)) (.v 2)) (.v 5)) (.v 3)) (.v 4)) (.mul 2 (.v 0))
private noncomputable def _fqr87:FQ.R:=.lt (.sub (.v 0) (.v 1)) (.v 2)
private noncomputable def _fqr88:FQ.R:=.le (.v 3) (.add (.v 4) (.mul 2 (.v 5)))
private noncomputable def _fqr89:FQ.R:=.eq (.add (.v 6) (.mul 2 (.v 5))) (.add (.add (.v 7) (.mul 2 (.v 8))) (.v 9))
private noncomputable def _fqr90:FQ.R:=.le (.sub (.sub (.add (.add (.mul 2 (.v 7)) (.v 2)) (.v 9)) (.v 6)) (.v 0)) (.mul 2 (.v 3))
private noncomputable def _fqr91:FQ.R:=.eq (.v 9) (.k 0)
private noncomputable def _fqr92:FQ.R:=.eq (.v 8) (.k 0)
private noncomputable def _fqr93:FQ.R:=.eq (.v 6) (.add (.mul 2 (.v 4)) (.v 1))
private noncomputable def _fqr94:FQ.R:=.lt (.v 0) (.add (.add (.mul 2 (.v 1)) (.v 2)) (.v 3))
private noncomputable def _fqr95:FQ.R:=.le (.v 4) (.add (.v 5) (.mul 2 (.v 6)))
private noncomputable def _fqr96:FQ.R:=.eq (.add (.v 1) (.mul 2 (.v 6))) (.add (.add (.v 7) (.mul 2 (.v 8))) (.v 9))
private noncomputable def _fqr97:FQ.R:=.le (.sub (.add (.add (.add (.mul 2 (.v 7)) (.v 1)) (.v 9)) (.v 2)) (.v 0)) (.mul 2 (.v 4))
private noncomputable def _fqr98:FQ.R:=.eq (.v 1) (.add (.mul 2 (.v 5)) (.v 3))
private noncomputable def _fqr99:FQ.R:=.lt (.sub (.add (.add (.add (.add (.mul 4 (.v 0)) (.v 1)) (.mul 6 (.v 2))) (.mul 18 (.v 3))) (.v 4)) (.v 5)) (.add (.add (.mul 4 (.v 6)) (.mul 2 (.v 7))) (.v 8))
private noncomputable def _fqr100:FQ.R:=.le (.add (.add (.mul 4 (.sub (.v 9) (.add (.v 7) (.mul 2 (.v 10))))) (.mul 2 (.v 7))) (.v 8)) (.add (.add (.add (.add (.v 1) (.mul 6 (.v 2))) (.v 3)) (.v 4)) (.mul 4 (.sub (.mul 2 (.v 11)) (.v 9))))
private noncomputable def _fqr101:FQ.R:=.le (.v 6) (.add (.sub (.mul 2 (.v 9)) (.add (.v 7) (.mul 2 (.v 10)))) (.mul 2 (.v 3)))
private noncomputable def _fqr102:FQ.R:=.le (.sub (.mul 2 (.v 11)) (.mul 2 (.v 3))) (.v 0)
private noncomputable def _fqr103:FQ.R:=.le (.v 5) (.v 3)
private noncomputable def _fqr104:FQ.R:=.lt (.sub (.add (.add (.add (.add (.mul 5 (.v 0)) (.mul 2 (.v 1))) (.mul 6 (.v 2))) (.mul 22 (.v 3))) (.v 4)) (.v 5)) (.add (.add (.mul 5 (.v 6)) (.mul 2 (.v 7))) (.v 8))
private noncomputable def _fqr105:FQ.R:=.le (.add (.add (.mul 5 (.sub (.v 9) (.add (.v 7) (.mul 2 (.v 10))))) (.mul 2 (.v 7))) (.v 8)) (.sub (.add (.add (.add (.add (.mul 2 (.v 1)) (.mul 6 (.v 2))) (.mul 2 (.v 3))) (.v 4)) (.mul 5 (.sub (.mul 2 (.v 11)) (.v 9)))) (.v 5))
@[reducible] private noncomputable def _fqc0:List FQ.C:=[⟨[_fqr0,_fqr1],[1,1]⟩]
private theorem _fqk0:FQ.allOk 2 _fqc0=true:=by decide +kernel
@[reducible] private noncomputable def _fqc1:List FQ.C:=[⟨[_fqr11,_fqr12,_fqr13],[1,1,1]⟩,⟨[_fqr61,_fqr62,_fqr63],[1,1,1]⟩,⟨[_fqr64,_fqr65,_fqr63],[1,1,1]⟩]
private theorem _fqk1:FQ.allOk 3 _fqc1=true:=by decide +kernel
@[reducible] private noncomputable def _fqc2:List FQ.C:=[⟨[_fqr58,_fqr59,_fqr60],[1,1,1]⟩,⟨[_fqr66,_fqr67,_fqr68],[1,1,1]⟩,⟨[_fqr69,_fqr70,_fqr68],[1,1,1]⟩]
private theorem _fqk2:FQ.allOk 4 _fqc2=true:=by decide +kernel
@[reducible] private noncomputable def _fqc3:List FQ.C:=[⟨[_fqr21,_fqr22,_fqr23,_fqr24],[1,4,1,2]⟩,⟨[_fqr38,_fqr39,_fqr40,_fqr41],[1,1,1,1]⟩,⟨[_fqr80,_fqr81,_fqr82,_fqr32],[1,1,(-1),1]⟩]
private theorem _fqk3:FQ.allOk 5 _fqc3=true:=by decide +kernel
@[reducible] private noncomputable def _fqc4:List FQ.C:=[⟨[_fqr75,_fqr76,_fqr77],[1,1,(-1)]⟩,⟨[_fqr78,_fqr79,_fqr77],[1,1,(-1)]⟩,⟨[_fqr83,_fqr84,_fqr77],[1,1,(-1)]⟩,⟨[_fqr85,_fqr86,_fqr77],[1,1,(-1)]⟩]
private theorem _fqk4:FQ.allOk 6 _fqc4=true:=by decide +kernel
@[reducible] private noncomputable def _fqc5:List FQ.C:=[⟨[_fqr25,_fqr26,_fqr27],[1,1,1]⟩,⟨[_fqr71,_fqr72,_fqr73,_fqr74],[1,1,2,(-1)]⟩]
private theorem _fqk5:FQ.allOk 7 _fqc5=true:=by decide +kernel
@[reducible] private noncomputable def _fqc6:List FQ.C:=[⟨[_fqr28,_fqr29,_fqr30,_fqr31,_fqr32,_fqr33,_fqr34],[3,1,2,1,3,2,(-12)]⟩,⟨[_fqr35,_fqr36,_fqr37],[1,1,(-4)]⟩]
private theorem _fqk6:FQ.allOk 8 _fqc6=true:=by decide +kernel
@[reducible] private noncomputable def _fqc7:List FQ.C:=[⟨[_fqr2,_fqr3,_fqr4,_fqr5,_fqr6],[1,1,(-1),2,2]⟩,⟨[_fqr7,_fqr8,_fqr9,_fqr5,_fqr10],[1,1,(-1),2,2]⟩,⟨[_fqr14,_fqr8,_fqr9,_fqr15,_fqr10],[1,1,(-1),2,2]⟩,⟨[_fqr16,_fqr3,_fqr4,_fqr15,_fqr6],[1,1,(-1),2,2]⟩,⟨[_fqr87,_fqr88,_fqr89,_fqr90,_fqr91,_fqr92,_fqr93],[1,2,2,1,1,4,(-1)]⟩,⟨[_fqr94,_fqr95,_fqr96,_fqr97,_fqr91,_fqr92,_fqr98],[1,2,2,1,1,4,(-1)]⟩]
private theorem _fqk7:FQ.allOk 10 _fqc7=true:=by decide +kernel
@[reducible] private noncomputable def _fqc8:List FQ.C:=[⟨[_fqr17,_fqr18,_fqr19,_fqr20],[1,1,5,5]⟩]
private theorem _fqk8:FQ.allOk 11 _fqc8=true:=by decide +kernel
@[reducible] private noncomputable def _fqc9:List FQ.C:=[⟨[_fqr99,_fqr100,_fqr101,_fqr102,_fqr103],[1,1,4,4,1]⟩,⟨[_fqr104,_fqr105,_fqr101,_fqr102],[1,1,5,5]⟩]
private theorem _fqk9:FQ.allOk 12 _fqc9=true:=by decide +kernel
@[reducible] private noncomputable def _fqc10:List FQ.C:=[⟨[_fqr42,_fqr43,_fqr44,_fqr45,_fqr46,_fqr47],[1,1,1,(-2),(-1),2]⟩,⟨[_fqr48,_fqr49,_fqr50,_fqr45,_fqr51,_fqr47],[1,1,(-1),(-2),1,2]⟩,⟨[_fqr52,_fqr53,_fqr54,_fqr55,_fqr56,_fqr57],[1,1,2,4,(-1),(-1)]⟩]
private theorem _fqk10:FQ.allOk 13 _fqc10=true:=by decide +kernel
end _FQCerts


set_option linter.all false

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
  have hB:=penalty_bound_311 x (h+i) hx (by exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk0 0 ζ hh))
  rw[show x-(h+i)=x-h-i by ring] at hB
  have hA:=penalty_bound_311 x a hx ha
  change g-i-R-(max 0 (x-h-i)+1)/2≤P at hb
  change o+g-a-R-(max 0 (x-a)+1)/2≤Q at hw
  have ht:o+2*g=sig+2*x+e:=by dsimp[x,sig,e]; ring
  have hr':2*R = -sig-i-a:=by dsimp[sig]; linarith only[hr]
  have hP:2*sig+a+e-o-i≤2*P:=by exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk7 0 ζ hr' ht hB hb)
  have hQ:2*sig+o+e+i-a≤2*Q:=by exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk7 1 ζ hr' ht hA hw)
  have hpos:0≤2*m-(o+2*g):=by exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk1 0 ζ deep hm)
  rw[max_eq_right hpos] at hl
  have extra:0<a → 0<x → 2*sig+o+e+i-a+2≤2*Q:=by
   intro ap xp
   have hpa:(max 0 (x-a)+1)/2≤x-1:=by clear * - ap xp; omega
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk7 2 ζ hr' ht hpa hw)
  have hs:0<sig:=by clear * - deep sig; unfold sig; omega
  have core:5*sig+2*o+a%2≤2*P+6*C+2*i+a+5*e:=by
   have moreP:0<h+i → 0<x → 2*sig+a+e-o-i+2≤2*P:=by
    intro ap xp
    have hpb:(max 0 (x-h-i)+1)/2≤x-1:=by clear * - ap xp; omega
    exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk7 3 ζ hr' ht hpb hb)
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
  exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk8 0 ζ core hl hk)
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
  have hB:=penalty_bound_311 x (h+i) hx (by exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk0 0 ζ hh))
  rw[show x-(h+i)=x-h-i by ring] at hB
  have hA:=penalty_bound_311 x a hx ha
  change g-i-R-(max 0 (x-h-i)+1)/2≤P at hb
  change o+g-a-R-(max 0 (x-a)+1)/2≤Q at hw
  have ht:o+2*g=sig+2*x+e:=by dsimp[x,sig,e]; ring
  have hr':2*R = -sig-i-a:=by dsimp[sig]; linarith only[hr]
  have hP:2*sig+a+e-o-i≤2*P:=by exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk7 0 ζ hr' ht hB hb)
  have hQ:2*sig+o+e+i-a≤2*Q:=by exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk7 1 ζ hr' ht hA hw)
  have hpos:0≤2*m-(o+2*g):=by exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk1 0 ζ deep hm)
  rw[max_eq_right hpos] at hl
  have extra:0<a → 0<x → 2*sig+o+e+i-a+2≤2*Q:=by
   intro ap xp
   have hpa:(max 0 (x-a)+1)/2≤x-1:=by clear * - ap xp; omega
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk7 2 ζ hr' ht hpa hw)
  have moreP:0<h+i → 0<x → 2*sig+a+e-o-i+2≤2*P:=by
   intro ap xp
   have hpb:(max 0 (x-h-i)+1)/2≤x-1:=by clear * - ap xp; omega
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk7 3 ζ hr' ht hpb hb)
  have hs:0<sig:=by clear * - deep sig; unfold sig; omega
  have core:4*sig+2*o+a%2≤P+6*C+i+a+4*e:=by
   have hcq':2*Q+o-3≤4*C:=by
    have h1:o-1≤2*(o/2):=by clear * -; omega
    have h2:Q-o/2-1≤2*((Q-o/2)/2):=by clear * -; omega
    exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk3 0 ζ hcq h1 h2)
   have hcapQ:4*C≥2*sig+2*o+e+i-a-3:=by exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk5 0 ζ hcq' hQ)
   by_contra bad
   have e0:e=0:=by
    rcases he with e0|e1
    · exact e0
    · have ha2 : a % 2 ≤ 1 := by clear * -; omega
      have hi0 : 0 ≤ i := by rcases site with rfl|rfl <;> norm_num
      exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk6 0 hcapQ hP (Int.not_le.mp (bad)) ho hi0 ha2 e1)
   have os:o%2=sig%2:=Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (by
    rw[show o-sig=2*(x-g) by linarith only[ht,e0]]; exact Int.mul_emod_right 2 _)
   have ap:a%2=(sig+i)%2:=Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (by
    rw[show a-(sig+i)=2*(-R-sig-i) by linarith only[hr']]; exact Int.mul_emod_right 2 _)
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
   have hsig:sig=2*(sig/2)+o%2:=by have h2:sig=2*(sig/2)+sig%2:=(by clear * -; omega); linarith only[h2,os]
   have haq:a=2*(a/2)+a%2:=by clear * -; omega
   have hPe:P=o/2+2*((P-o/2)/2)+(P-o/2)%2:=by have h2:P-o/2=2*((P-o/2)/2)+(P-o/2)%2:=(by clear * -; omega); linarith only[h2]
   have hQe:Q=o/2+2*((Q-o/2)/2)+(Q-o/2)%2:=by have h2:Q-o/2=2*((Q-o/2)/2)+(Q-o/2)%2:=(by clear * -; omega); linarith only[h2]
   have hpr:(P-o/2)%2=0∨(P-o/2)%2=1:=by clear * -; omega
   have hqr:(Q-o/2)%2=0∨(Q-o/2)%2=1:=by clear * -; omega
   have hbad':4*sig+2*o+a%2>P+6*C+i+a:=by exact Int.not_le.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk6 1 ζ (Int.not_le.mp (bad)) e0)
   have hab:a≤2*o+1+i:=by exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk3 1 ζ hah hy' hh)
   have apply_core (dp dq:ℤ) (hpB:2*P≥2*sig+a-o-i+2*dp) (hqB:2*Q≥2*sig+o+i-a+2*dq)
     (hextra : (dp=1∧dq=1∧0<a) ∨ (dp=0∧dq=1∧0<a∧2*o+i≤a) ∨
               (dp=1∧dq=0∧a=0) ∨ (dp=0∧dq=0∧a=0∧2*o+i≤a) ∨
               (dp=0∧dq=0∧(a≤i-o%2∨2*o+i+o%2≤a))) : False :=
    first_four_six_core (o/2) (o%2) (sig/2) (a/2) (a%2) ((P-o/2)/2) ((P-o/2)%2) ((Q-o/2)/2) ((Q-o/2)%2) C i dp dq
     hpar hpr hqr hcp hcq
     (by exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk10 0 ζ hpB hoq hsig haq hPe)) (by exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk10 1 ζ hqB hoq hsig haq hQe))
     (by exact Int.not_le.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk10 2 ζ hbad' hoq hsig haq hPe)) (by exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk2 0 ζ ho hoq)) (by exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk1 1 ζ ha haq))
     (by exact Int.not_le.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk1 2 ζ hs hsig)) (by exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk2 1 ζ hp hPe)) (by exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk2 2 ζ hp' hPe))
     (by exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk2 2 ζ hq hQe)) (by exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk5 1 ζ hab hoq haq))
     (by rw[←hoq,←haq]; exact hextra)
   by_cases xp:0< x
   ·by_cases ha0:0< a
    ·have hQ2:=extra ha0 xp
     by_cases hh0:0< h+i
     ·have hP2:=moreP hh0 xp
      exact apply_core 1 1 (by exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk4 0 ζ hP2 e0)) (by exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk4 1 ζ hQ2 e0)) (Or.inl ⟨rfl,rfl,ha0⟩)
     ·have hh1:2*o+i≤a:=by exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk3 2 ζ (Int.not_lt.mp (hh0)) hah hy)
      exact apply_core 0 1 (by exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk4 2 ζ hP e0)) (by exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk4 1 ζ hQ2 e0)) (Or.inr (Or.inl ⟨rfl,rfl,ha0,hh1⟩))
    ·have ha1:a=0:=by linarith only[ha,ha0]
     by_cases hh0:0< h+i
     ·have hP2:=moreP hh0 xp
      exact apply_core 1 0 (by exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk4 0 ζ hP2 e0)) (by exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk4 3 ζ hQ e0)) (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,ha1⟩)))
     ·have hh1:2*o+i≤a:=by exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk3 2 ζ (Int.not_lt.mp (hh0)) hah hy)
      exact apply_core 0 0 (by exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk4 2 ζ hP e0)) (by exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk4 3 ζ hQ e0)) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,ha1,hh1⟩))))
   ·have hx0:x=0:=by linarith only[hx,xp]
    have lim:a≤i-o%2∨2*o+i+o%2≤a:=by
     rcases le_total P Q with hpq|hpq
     · rw[min_eq_left hpq] at oddMin; left; exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk7 4 ζ oddMin ht hP e0 hx0 hoq)
     · rw[min_eq_right hpq] at oddMin; right; exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk7 5 ζ oddMin ht hQ e0 hx0 hoq)
    exact apply_core 0 0 (by exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk4 2 ζ hP e0)) (by exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk4 3 ζ hQ e0)) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,lim⟩))))
  dsimp only[sig,e] at core
  exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk9 0 ζ core hl hk allow.2)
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
  have hB:=penalty46 x (h+i) hx (by exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk0 0 ζ hh))
  rw[show x-(h+i)=x-h-i by ring] at hB
  have hA:=penalty46 x a hx ha
  change g-i-R-(max 0 (x-h-i)+1)/2≤P at hb
  change o+g-a-R-(max 0 (x-a)+1)/2≤Q at hw
  have ht:o+2*g=sig+2*x+e:=by dsimp[x,sig,e]; ring
  have hr':2*R = -sig-i-a:=by dsimp[sig]; linarith only[hr]
  have hP:2*sig+a+e-o-i≤2*P:=by exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk7 0 ζ hr' ht hB hb)
  have hQ:2*sig+o+e+i-a≤2*Q:=by exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk7 1 ζ hr' ht hA hw)
  have hpos:0≤2*m-(o+2*g):=by exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk1 0 ζ deep hm)
  rw[max_eq_right hpos] at hl
  have extra:0<a → 0<x → 2*sig+o+e+i-a+2≤2*Q:=by
   intro ap xp
   have hpa:(max 0 (x-a)+1)/2≤x-1:=by clear * - ap xp; omega
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk7 2 ζ hr' ht hpa hw)
  have hs:0<sig:=by clear * - deep sig; unfold sig; omega
  have core:5*sig+2*o+a%2≤2*P+6*C+2*i+a+5*e-b:=by
   have moreP:0<h+i → 0<x → 2*sig+a+e-o-i+2≤2*P:=by
    intro ap xp
    have hpb:(max 0 (x-h-i)+1)/2≤x-1:=by clear * - ap xp; omega
    exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk7 3 ζ hr' ht hpb hb)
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
  exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk9 1 ζ core hl hk)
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
