import ProximityPrize.SubmissionBinaryLower.TMiddle69
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl lY Fl ubQ
section
open jZ ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] jF
set_option maxHeartbeats 2300000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:kA} {s:pX D} {p q r:K[X]} {R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}

local notation "∂" => rationalDerivative
lemma u39 (data:A.OR B r):ext (apk data)≠0:=agx
  (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (adZ B.abU)
   (mul_ne_zero (pow_ne_zero _ (adZ (C_ne_zero.mpr A.gamma_ne))) (adZ D.GV)))
   (pow_ne_zero _ data.bYG)) data.aL9)
   (mul_ne_zero (pow_ne_zero _ data.aMX) (A.ulL B)))

lemma lrT (A:CQ s p q R T):
 ∂ (ext (ji A.Y))=(ext (ji A.lU.den))^4:=by
 have a (p:K[X]):(p^2).derivative=0:=by
  rw[pow_two,derivative_mul,mul_comm (derivative p) p]
  exact CharTwo.add_self_eq_zero _
 have b (p:K[X]):(p^4).derivative=0:=by rw[show (4:ℕ)=2*2 by decide,pow_mul,a]
 have c:(Kr (C A.eta) A.lU.num A.lU.den).derivative=A.lU.den^4:=by
  simp only[Kr,derivative_add,derivative_mul,b,derivative_X,a,mul_zero,zero_mul,add_zero,zero_add,mul_one]
 change ∂ (ext (algebraMap K[X] E (Kr (C A.eta) A.lU.num A.lU.den)))=_
 rw[uh8,ufU,c,map_pow,map_pow]

lemma lrP (A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q):
 ∂ (ext (A.Rq B)*ext (ji A.Y))=ext (ji (A.ab7 B))^4:=by
 rw[TA,aZU,lrT]
 have h:B.den^4*A.Y+Kr (C A.eta) B.num B.den*A.lU.den^4=(A.ab7 B)^4:=by
  unfold CQ.Y CQ.ab7 Kr
  rw[show ∀x y:K[X],(x+y)^4=x^4+y^4 from fun x y=>add_pow_char_pow x y 2 2] -- split ab7
  linear_combination CharTwo.two_eq_zero (R:=K[X])*B.den^4*A.lU.den^4*(Polynomial.X+(C A.eta)^2*Polynomial.X^2)
 have t:=congrArg ext (congrArg ji h)
 simp only[map_mul,map_add,map_pow] at t
 exact t

private lemma l1p {a y v:EL} (b:a≠0) (yn:y≠0) (c:v≠0):
 ∂ (a*y*v)/(a*y*v)=∂ a/a+∂ (y*v)/(y*v):=by
 rw[mul_assoc,TA]
 field_simp
 <;>ring

lemma hHE (data:A.OR B r):
 ∂ (ext (apk data)*ext (A.Rq B)*ext (ji A.Y))/
   (ext (apk data)*ext (A.Rq B)*ext (ji A.Y))=
 ∂ (ext (apk data))/ext (apk data)+(ext (A.arz B))^4/
   ((ext (ji (C A.gamma)))^4*ext (A.Rq B)*ext (ji A.Y)):=by
 have b:ext (ji A.Y)≠0:=agf (uic A.lU.coprime).ne_zero
 have a:=agf (C_ne_zero.mpr A.gamma_ne)
 rw[l1p (u39 data) (agx (A.ulL B)) b,
    lrP,CQ.arz,map_mul,mul_pow,mul_assoc,
    mul_div_mul_left _ _ (pow_ne_zero 4 a)]

private lemma lr4 {g l y k w z a v u:E} (d:w≠0) (yn:y≠0) (f:v≠0)
 (b:g*l=w^2*y) (e:E):
 (e^(2^5)*(a^2*g)*z^2*(k^2*u)/(v^2*(1:E)))*y=
  (e^16*a*g*z*k/(v*w))^2*(l*u):=by
 rw[mul_one,div_mul_eq_mul_div]
 have c:g*y=g^2*l/w^2:=by
  rw[eq_div_iff (pow_ne_zero 2 d)]
  linear_combination -g*b
 rw[show e^(2^5)*(a^2*g)*z^2*(k^2*u)*y=e^32*a^2*z^2*k^2*u*(g*y) by norm_num;ring,c]
 field_simp
 <;>ring

lemma lr2 (data:A.OR B r) (e:K[X]) (b:B.den=e^(2^5)):
 ∃ C₀:EL,ext (apk data)*ext (A.Rq B)*ext (ji A.Y)=
   C₀^2*(ext (ji (D.gj 1)/ji jF)*ext data.direction):=by
 have c:ji (D.gj 2)*(ji (D.gj 1)/ji jF)=A.lU.next^2*ji A.Y:=by
  rw[←mul_div_assoc,←map_mul]
  exact A.lU.factor
 have y:ji A.Y≠0:=adZ (uic A.lU.coprime).ne_zero
 have a:=lr4 (k:=A.adO) (u:=data.direction) (a:=ji (C A.gamma))
   (z:=A.bcW B) A.lU.next_ne y data.aMX c (ji e)
 have h:apk data*A.Rq B*ji A.Y=
   (ji e^16*ji (C A.gamma)*ji (D.gj 2)*A.bcW B*A.adO/(A.apl B*A.lU.next))^2*
   (ji (D.gj 1)/ji jF*data.direction):=by
  rw[←a,apk,CQ.OR.S,data.det,b,map_pow,mul_one,
     ←div_div,div_mul_cancel₀ _ (A.ulL B)]
 refine⟨ext (ji e^16*ji (C A.gamma)*ji (D.gj 2)*A.bcW B*A.adO/(A.apl B*A.lU.next)),?_⟩
 simpa only[map_mul,map_pow] using congrArg ext h

private lemma l0D {b c:EL} (n:c^2*b≠0):
 ∂ (c^2*b)/(c^2*b)=∂ b/b:=by
 have a:=left_ne_zero_of_mul n
 rw[TA,Z5.uzS,zero_mul,zero_add,mul_div_mul_left _ _ a]

lemma lr0 (data:A.OR B r) (e:K[X]) (a:B.den=e^(2^5)):
 ∂ (ext (apk data)*ext (A.Rq B)*ext (ji A.Y))/
   (ext (apk data)*ext (A.Rq B)*ext (ji A.Y))=
 ∂ (ext (ji (D.gj 1)/ji jF)*ext data.direction)/
   (ext (ji (D.gj 1)/ji jF)*ext data.direction):=by
 obtain⟨c,h⟩:=lr2 data e a
 rw[h]
 apply l0D
 rw[←h]
 exact mul_ne_zero (mul_ne_zero (u39 data) (agx (A.ulL B)))
   (agf (uic A.lU.coprime).ne_zero)

lemma ejb (data:A.OR B r) (e:K[X]) (a:B.den=e^(2^5)):
 ∂ (ext (apk data))/ext (apk data)+(ext (A.arz B))^4/
   ((ext (ji (C A.gamma)))^4*ext (A.Rq B)*ext (ji A.Y))=
 ∂ (ext (ji (D.gj 1)/ji jF)*ext data.direction)/
   (ext (ji (D.gj 1)/ji jF)*ext data.direction):=
 (hHE data).symm.trans (lr0 data e a)
