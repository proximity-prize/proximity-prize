import ProximityPrize.SubmissionBinaryLower.CombJoint73
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.ucG.utT
open ucw Polynomial
variable {F:Type} [Field F] [CharP F 2] (η:BF64→+*F) (x y:F)
structure Row where
 a:Table
 b:Table
 c:Table
def cond (d e f:F) (p:Row):Prop:=
 A2O η x y p.a*d+A2O η x y p.b*e+A2O η x y p.c*f=0
def minor (p q r:Row):Table:=
 join (times p.a (join (times q.b r.c) (times q.c r.b)))
  (join (times p.b (join (times q.c r.a) (times q.a r.c)))
   (times p.c (join (times q.a r.b) (times q.b r.a))))
private theorem Adi (a b c d e f g h i u v w:F)
 (p:a*u+b*v+c*w=0) (q:d*u+e*v+f*w=0) (r:g*u+h*v+i*w=0)
 (nz:¬(u=0/\ v=0/\ w=0)):
 a*(e*i+f*h)+(b*(f*g+d*i)+c*(d*h+e*g))=0:=by
 suffices a*(e*i-f*h)+(b*(f*g-d*i)+c*(d*h-e*g))=0 by
  simpa only[sub_eq_add_neg,CharTwo.neg_eq] using this
 by_contra KG
 apply nz
 refine ⟨(mul_eq_zero.mp ?_).resolve_left KG,(mul_eq_zero.mp ?_).resolve_left KG,
  (mul_eq_zero.mp ?_).resolve_left KG⟩
 .linear_combination (e*i-f*h)*p+(c*h-b*i)*q+(b*f-c*e)*r
 .linear_combination (f*g-d*i)*p+(a*i-c*g)*q+(c*d-a*f)*r
 .linear_combination (d*h-e*g)*p+(b*g-a*h)*q+(a*e-b*d)*r
theorem Dn6 {u v w:F} (KG:¬(u=0/\ v=0/\ w=0))
 {p q r:Row} (hp:cond η x y u v w p) (hq:cond η x y u v w q) (hr:cond η x y u v w r):
 A2O η x y (minor p q r)=0:=by
 simp only[minor,join_eq,DnB]
 exact Adi _ _ _ _ _ _ _ _ _ _ _ _ hp hq hr KG
def BFT:Row:=⟨[(0,0,HE 4276081777483313158),(1,0,HE 1074522060908590840)],
 [(0,0,HE 11631685921788281887),(1,0,HE 387041488522666014)],
 [(0,0,HE 6749146947720827536),(1,0,HE 5045339243370053203)]⟩
def Azr:Row:=⟨[(0,0,HE 13765756526496780116),(0,1,HE 1074522060908590840),(2,0,HE 9171667138452022502)],
 [(0,0,HE 6141881015745780695),(0,1,HE 387041488522666014),(2,0,HE 8337153309588274670)],
 [(0,0,HE 8237651819292886876),(0,1,HE 5045339243370053203),(2,0,HE 8339226412449236583)]⟩
def A6v:Row:=⟨[(0,0,HE 278913601479106957),(0,2,HE 9171667138452022502),(4,0,HE 7881991909562764362)],
 [(0,0,HE 10703953886579992834),(0,2,HE 8337153309588274670),(4,0,HE 622622259724323154)],
 [(0,0,HE 13711180820464102358),(0,2,HE 8339226412449236583),(4,0,HE 12458551827283060433)]⟩
def Ayb:Row:=⟨[(0,0,HE 2767132655175459316),(0,4,HE 7881991909562764362),(8,0,HE 17853402738240792278)],
 [(0,0,HE 335114514466586329),(0,4,HE 622622259724323154),(8,0,HE 7174997710184244808)],
 [(0,0,HE 2275674601716742599),(0,4,HE 12458551827283060433),(8,0,HE 2434451355739278868)]⟩
def A3p:Row:=⟨[(0,8,HE 17853402738240792278),(16,0,HE 12691879768217242245)],
 [(0,0,1),(0,8,HE 7174997710184244808),(16,0,HE 15050033436942468185)],
 [(0,0,HE 4824954489184847634),(0,8,HE 2434451355739278868),(16,0,HE 2548378003630840658)]⟩
def Awc:Row:=⟨[(0,16,HE 12691879768217242245)],
 [(0,16,HE 15050033436942468185)],
 [(0,0,1),(0,16,HE 2548378003630840658)]⟩
private theorem ImH:minor BFT Azr A6v=FV2:=by decide+kernel
private theorem K2:minor BFT Azr Ayb=Jfa:=by decide+kernel
private theorem K3:minor BFT A6v Ayb=Jfb:=by decide+kernel
private theorem K4:minor A6v Ayb Awc=(Bms IvP):=by decide+kernel
private theorem K5:minor A6v A3p Awc=(Bms IvQ):=by decide+kernel
private theorem K6:minor Ayb A3p Awc=(Bms (Bms ImB)):=by decide+kernel
theorem IfJ (u v w:F)
 (h0:cond η x y u v w BFT)
 (h1:cond η x y u v w Azr)
 (h2:cond η x y u v w A6v)
 (h3:cond η x y u v w Ayb)
 (h4:cond η x y u v w A3p)
 (h5:cond η x y u v w Awc)
 :u=0/\ v=0/\ w=0:=by
 by_contra nz
 apply Jlt η x y
 .have t:=Dn6 η x y nz h0 h1 h2
  rw[ImH] at t
  exact t
 .have t:=Dn6 η x y nz h0 h1 h3
  rw[K2] at t
  exact t
 .have t:=Dn6 η x y nz h0 h2 h3
  rw[K3] at t
  exact t
 .have t:=Dn6 η x y nz h2 h3 h5
  rw[K4,EG7,pow_eq_zero_iff (by decide)] at t
  exact t
 .have t:=Dn6 η x y nz h2 h4 h5
  rw[K5,EG7,pow_eq_zero_iff (by decide)] at t
  exact t
 .have t:=Dn6 η x y nz h3 h4 h5
  rw[K6,EG7,pow_eq_zero_iff (by decide),EG7,pow_eq_zero_iff (by decide)] at t
  exact t
end ProximityPrize.SubmissionBinaryLower.ucG.utT
