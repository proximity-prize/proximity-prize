import ProximityPrize.SubmissionBinaryLower.CombTiny73
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.ucG.uzx
open ucw Polynomial ProximityPrize.SubmissionBinaryLower.ucG.utT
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
def BFT:Row:=⟨[(0,0,HE 4800830744747395550),(1,0,HE 5284873151058028868)],
 [(0,0,HE 17791334446332098663),(1,0,HE 9661241923344332626)],
 [(0,0,HE 17519912406079907498),(1,0,HE 3111936117581452816)]⟩
def Azr:Row:=⟨[(0,0,HE 10614108507646113532),(2,0,HE 4525450624038210117)],
 [(0,0,HE 257664181066501583),(2,0,HE 11295569835831173907)],
 [(0,0,HE 12353974386161777738),(2,0,HE 16286818541440127772)]⟩
def A6v:Row:=⟨[(0,0,HE 13581380411741142073),(4,0,HE 3075520479859117194)],
 [(0,0,HE 12713593476838091707),(4,0,HE 9116415853257201863)],
 [(0,0,HE 10466590573335080916),(4,0,HE 4826219093100286082)]⟩
def Ayb:Row:=⟨[(0,0,HE 3473336957705789380),(8,0,HE 17722049729336737113)],
 [(0,0,HE 4116110844096889555),(8,0,HE 4149211038770109193)],
 [(0,0,HE 16275509821378468936),(8,0,HE 4679455265279132497)]⟩
def A3p:Row:=⟨[(0,0,HE 7998894775474008379),(16,0,HE 9152781441111352397)],
 [(0,0,HE 17557531421723745544),(16,0,HE 5843246549007903139)],
 [(0,0,HE 16799278633626733949),(16,0,HE 5183357211619902678)]⟩
def Awc:Row:=⟨[(32,0,HE 15160021135821277531)],
 [(32,0,HE 861329631678935818)],
 [(0,0,1),(32,0,HE 13094298359622854814)]⟩
private theorem ImH:minor BFT Azr A6v=FV2:=by decide+kernel
private theorem K2:minor Azr A6v Ayb=(Bms IvO):=by decide+kernel
private theorem K3:minor A6v Ayb A3p=(Bms (Bms ImA)):=by decide+kernel
private theorem K4:minor Ayb A3p Awc=(Bms (Bms (Bms JpP))):=by decide+kernel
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
 .have t:=Dn6 η x y nz h1 h2 h3
  rw[K2,EG7,pow_eq_zero_iff (by decide)] at t
  exact t
 .have t:=Dn6 η x y nz h2 h3 h4
  rw[K3,EG7,pow_eq_zero_iff (by decide),EG7,pow_eq_zero_iff (by decide)] at t
  exact t
 .have t:=Dn6 η x y nz h3 h4 h5
  rw[K4,EG7,pow_eq_zero_iff (by decide),EG7,pow_eq_zero_iff (by decide),EG7,pow_eq_zero_iff (by decide)] at t
  exact t
end ProximityPrize.SubmissionBinaryLower.ucG.uzx
