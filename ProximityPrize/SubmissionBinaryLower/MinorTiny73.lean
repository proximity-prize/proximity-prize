import ProximityPrize.SubmissionBinaryLower.CombTiny73
set_option Elab.async false

set_option linter.all false
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.JointTiny73
open B6444Field Polynomial ProximityPrize.SubmissionBinaryLower.B6444Jet.JointLow73
variable {F:Type} [Field F] [CharP F 2] (η:BF64 →+* F) (x y:F)

structure Row where
 a:Table
 b:Table
 c:Table
def cond (d e f:F) (p:Row):Prop:=
 atPoint η x y p.a*d+atPoint η x y p.b*e+atPoint η x y p.c*f=0
def minor (p q r:Row):Table:=
 join (times p.a (join (times q.b r.c) (times q.c r.b)))
  (join (times p.b (join (times q.c r.a) (times q.a r.c)))
   (times p.c (join (times q.a r.b) (times q.b r.a))))
private theorem vanish (a b c d e f g h i u v w:F)
 (p:a*u+b*v+c*w=0) (q:d*u+e*v+f*w=0) (r:g*u+h*v+i*w=0)
 (nz:¬(u=0 ∧ v=0 ∧ w=0)):
 a*(e*i+f*h)+(b*(f*g+d*i)+c*(d*h+e*g))=0:=by
 suffices a*(e*i-f*h)+(b*(f*g-d*i)+c*(d*h-e*g))=0 by
  simpa only[sub_eq_add_neg,CharTwo.neg_eq] using this
 by_contra bad
 apply nz
 refine ⟨(mul_eq_zero.mp ?_).resolve_left bad,(mul_eq_zero.mp ?_).resolve_left bad,
  (mul_eq_zero.mp ?_).resolve_left bad⟩
 ·linear_combination (e*i-f*h)*p+(c*h-b*i)*q+(b*f-c*e)*r
 ·linear_combination (f*g-d*i)*p+(a*i-c*g)*q+(c*d-a*f)*r
 ·linear_combination (d*h-e*g)*p+(b*g-a*h)*q+(a*e-b*d)*r
theorem needed {u v w:F} (bad:¬(u=0 ∧ v=0 ∧ w=0))
 {p q r:Row} (hp:cond η x y u v w p) (hq:cond η x y u v w q) (hr:cond η x y u v w r) :
 atPoint η x y (minor p q r)=0:=by
 simp only[minor,join_eq,times_eq]
 exact vanish _ _ _ _ _ _ _ _ _ _ _ _ hp hq hr bad
def row0:Row:=⟨[(0,0,elt 4800830744747395550),(1,0,elt 5284873151058028868)],
 [(0,0,elt 17791334446332098663),(1,0,elt 9661241923344332626)],
 [(0,0,elt 17519912406079907498),(1,0,elt 3111936117581452816)]⟩
def row1:Row:=⟨[(0,0,elt 10614108507646113532),(2,0,elt 4525450624038210117)],
 [(0,0,elt 257664181066501583),(2,0,elt 11295569835831173907)],
 [(0,0,elt 12353974386161777738),(2,0,elt 16286818541440127772)]⟩
def row2:Row:=⟨[(0,0,elt 13581380411741142073),(4,0,elt 3075520479859117194)],
 [(0,0,elt 12713593476838091707),(4,0,elt 9116415853257201863)],
 [(0,0,elt 10466590573335080916),(4,0,elt 4826219093100286082)]⟩
def row3:Row:=⟨[(0,0,elt 3473336957705789380),(8,0,elt 17722049729336737113)],
 [(0,0,elt 4116110844096889555),(8,0,elt 4149211038770109193)],
 [(0,0,elt 16275509821378468936),(8,0,elt 4679455265279132497)]⟩
def row4:Row:=⟨[(0,0,elt 7998894775474008379),(16,0,elt 9152781441111352397)],
 [(0,0,elt 17557531421723745544),(16,0,elt 5843246549007903139)],
 [(0,0,elt 16799278633626733949),(16,0,elt 5183357211619902678)]⟩
def row5:Row:=⟨[(32,0,elt 15160021135821277531)],
 [(32,0,elt 861329631678935818)],
 [(0,0,1),(32,0,elt 13094298359622854814)]⟩
private theorem okm012:minor row0 row1 row2=m012:=by decide +kernel
private theorem okm123r:minor row1 row2 row3=(twice m123r):=by decide +kernel
private theorem okm234rr:minor row2 row3 row4=(twice (twice m234rr)):=by decide +kernel
private theorem okm345rrr:minor row3 row4 row5=(twice (twice (twice m345rrr))):=by decide +kernel
theorem onlyZero (u v w:F)
 (h0:cond η x y u v w row0)
 (h1:cond η x y u v w row1)
 (h2:cond η x y u v w row2)
 (h3:cond η x y u v w row3)
 (h4:cond η x y u v w row4)
 (h5:cond η x y u v w row5)
 : u=0 ∧ v=0 ∧ w=0:=by
 by_contra nz
 apply exclude73 η x y
 ·have t:=needed η x y nz h0 h1 h2
  rw[okm012] at t
  exact t
 ·have t:=needed η x y nz h1 h2 h3
  rw[okm123r,twice_eq,pow_eq_zero_iff (by decide)] at t
  exact t
 ·have t:=needed η x y nz h2 h3 h4
  rw[okm234rr,twice_eq,pow_eq_zero_iff (by decide),twice_eq,pow_eq_zero_iff (by decide)] at t
  exact t
 ·have t:=needed η x y nz h3 h4 h5
  rw[okm345rrr,twice_eq,pow_eq_zero_iff (by decide),twice_eq,pow_eq_zero_iff (by decide),twice_eq,pow_eq_zero_iff (by decide)] at t
  exact t
end ProximityPrize.SubmissionBinaryLower.B6444Jet.JointTiny73
