import ProximityPrize.SubmissionBinaryLower.CompanionLg68
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.JointLow73
open B6444Field Polynomial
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
def row0:Row:=⟨[(0,0,elt 4276081777483313158),(1,0,elt 1074522060908590840)],
 [(0,0,elt 11631685921788281887),(1,0,elt 387041488522666014)],
 [(0,0,elt 6749146947720827536),(1,0,elt 5045339243370053203)]⟩
def row1:Row:=⟨[(0,0,elt 13765756526496780116),(0,1,elt 1074522060908590840),(2,0,elt 9171667138452022502)],
 [(0,0,elt 6141881015745780695),(0,1,elt 387041488522666014),(2,0,elt 8337153309588274670)],
 [(0,0,elt 8237651819292886876),(0,1,elt 5045339243370053203),(2,0,elt 8339226412449236583)]⟩
def row2:Row:=⟨[(0,0,elt 278913601479106957),(0,2,elt 9171667138452022502),(4,0,elt 7881991909562764362)],
 [(0,0,elt 10703953886579992834),(0,2,elt 8337153309588274670),(4,0,elt 622622259724323154)],
 [(0,0,elt 13711180820464102358),(0,2,elt 8339226412449236583),(4,0,elt 12458551827283060433)]⟩
def row3:Row:=⟨[(0,0,elt 2767132655175459316),(0,4,elt 7881991909562764362),(8,0,elt 17853402738240792278)],
 [(0,0,elt 335114514466586329),(0,4,elt 622622259724323154),(8,0,elt 7174997710184244808)],
 [(0,0,elt 2275674601716742599),(0,4,elt 12458551827283060433),(8,0,elt 2434451355739278868)]⟩
def row4:Row:=⟨[(0,8,elt 17853402738240792278),(16,0,elt 12691879768217242245)],
 [(0,0,1),(0,8,elt 7174997710184244808),(16,0,elt 15050033436942468185)],
 [(0,0,elt 4824954489184847634),(0,8,elt 2434451355739278868),(16,0,elt 2548378003630840658)]⟩
def row5:Row:=⟨[(0,16,elt 12691879768217242245)],
 [(0,16,elt 15050033436942468185)],
 [(0,0,1),(0,16,elt 2548378003630840658)]⟩
private theorem okm012:minor row0 row1 row2=m012:=by decide +kernel
private theorem okm013:minor row0 row1 row3=m013:=by decide +kernel
private theorem okm023:minor row0 row2 row3=m023:=by decide +kernel
private theorem okm235r:minor row2 row3 row5=(twice m235r):=by decide +kernel
private theorem okm245r:minor row2 row4 row5=(twice m245r):=by decide +kernel
private theorem okm345rr:minor row3 row4 row5=(twice (twice m345rr)):=by decide +kernel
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
 ·have t:=needed η x y nz h0 h1 h3
  rw[okm013] at t
  exact t
 ·have t:=needed η x y nz h0 h2 h3
  rw[okm023] at t
  exact t
 ·have t:=needed η x y nz h2 h3 h5
  rw[okm235r,twice_eq,pow_eq_zero_iff (by decide)] at t
  exact t
 ·have t:=needed η x y nz h2 h4 h5
  rw[okm245r,twice_eq,pow_eq_zero_iff (by decide)] at t
  exact t
 ·have t:=needed η x y nz h3 h4 h5
  rw[okm345rr,twice_eq,pow_eq_zero_iff (by decide),twice_eq,pow_eq_zero_iff (by decide)] at t
  exact t
end ProximityPrize.SubmissionBinaryLower.B6444Jet.JointLow73
