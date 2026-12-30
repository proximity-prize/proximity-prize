import ProximityPrize.SubmissionBinaryLower.TMiddle69
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ube ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] LY
set_option maxHeartbeats 2300000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
local notation "∂" => Ou
theorem u39 (data:A.AFC B r):ext (A6U data)≠0:=AWI
  (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (AXR B.ASI)
   (mul_ne_zero (pow_ne_zero _ (AXR (C_ne_zero.mpr A.AoP))) (AXR D.ucc)))
   (pow_ne_zero _ data.terminalZ_ne)) data.S_ne)
   (mul_ne_zero (pow_ne_zero _ data.terminalV_ne) (A.ulL B)))
theorem Rqi (A:Ym s p q R T):
 ∂ (ext (KT A.Y))=(ext (KT A.Ow.den))^4:=by
 have der₂ (p:K[X]):(p^2).derivative=0:=by
  rw[pow_two,derivative_mul,mul_comm (derivative p) p]
  exact CharTwo.add_self_eq_zero _
 have der₄ (p:K[X]):(p^4).derivative=0:=by rw[show (4:ℕ)=2*2 by decide,pow_mul,der₂]
 have Gbp:(ACN (C A.eta) A.Ow.num A.Ow.den).derivative=A.Ow.den^4:=by
  simp only[ACN,derivative_add,derivative_mul,der₄,derivative_X,der₂,mul_zero,zero_mul,add_zero,zero_add,mul_one]
 change ∂ (ext (algebraMap K[X] E (ACN (C A.eta) A.Ow.num A.Ow.den)))=_
 rw[uh8,ufU,Gbp,map_pow,map_pow]
theorem Rqe (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q):
 ∂ (ext (A.AHp B)*ext (KT A.Y))=ext (KT (A.AFX B))^4:=by
 rw[ugO,EYt,Rqi]
 have h:B.den^4*A.Y+ACN (C A.eta) B.num B.den*A.Ow.den^4=(A.AFX B)^4:=by
  unfold Ym.Y Ym.AFX ACN
  rw[show ∀x y:K[X],(x+y)^4=x^4+y^4 from fun x y=>add_pow_char_pow x y 2 2]
  linear_combination CharTwo.two_eq_zero (R:=K[X])*B.den^4*A.Ow.den^4*(Polynomial.X+(C A.eta)^2*Polynomial.X^2)
 have t:=congrArg ext (congrArg KT h)
 simp only [map_mul,map_add,map_pow] at t
 exact t
private theorem K4 {a y v:EL} (an:a≠0) (yn:y≠0) (vn:v≠0):
 ∂ (a*y*v)/(a*y*v)=∂ a/a+∂ (y*v)/(y*v):=by
 rw[mul_assoc,ugO]
 field_simp
 <;>ring
theorem MwA (data:A.AFC B r):
 ∂ (ext (A6U data)*ext (A.AHp B)*ext (KT A.Y))/
   (ext (A6U data)*ext (A.AHp B)*ext (KT A.Y))=
 ∂ (ext (A6U data))/ext (A6U data)+(ext (A.BGx B))^4/
   ((ext (KT (C A.gamma)))^4*ext (A.AHp B)*ext (KT A.Y)):=by
 have ny:ext (KT A.Y)≠0:=At2 (uic A.Ow.coprime).ne_zero
 have ng:=At2 (C_ne_zero.mpr A.AoP)
 rw[K4 (u39 data) (AWI (A.ulL B)) ny,
    Rqe,Ym.BGx,map_mul,mul_pow,mul_assoc,
    mul_div_mul_left _ _ (pow_ne_zero 4 ng)]
private theorem K2 {g l y k w z a v u:E} (wn:w≠0) (yn:y≠0) (vn:v≠0)
 (fac:g*l=w^2*y) (e:E):
 (e^(2^5)*(a^2*g)*z^2*(k^2*u)/(v^2*(1:E)))*y=
  (e^16*a*g*z*k/(v*w))^2*(l*u):=by
 rw[mul_one,div_mul_eq_mul_div]
 have al:g*y=g^2*l/w^2:=by
  rw[eq_div_iff (pow_ne_zero 2 wn)]
  linear_combination -g*fac
 rw[show e^(2^5)*(a^2*g)*z^2*(k^2*u)*y=e^32*a^2*z^2*k^2*u*(g*y) by norm_num;ring,al]
 field_simp
 <;>ring
theorem Rqq (data:A.AFC B r) (e:K[X]) (Zm:B.den=e^(2^5)):
 ∃ XP:EL,ext (A6U data)*ext (A.AHp B)*ext (KT A.Y)=
   XP^2*(ext (KT (D.gj 1)/KT LY)*ext data.direction):=by
 have fac:KT (D.gj 2)*(KT (D.gj 1)/KT LY)=A.Ow.next^2*KT A.Y:=by
  rw[<-mul_div_assoc,<-map_mul]
  exact A.Ow.factor
 have y:KT A.Y≠0:=AXR (uic A.Ow.coprime).ne_zero
 have a:=K2 (k:=A.AY2) (u:=data.direction) (a:=KT (C A.gamma))
   (z:=A.DED B) A.Ow.next_ne y data.terminalV_ne fac (KT e)
 have h:A6U data*A.AHp B*KT A.Y=
   (KT e^16*KT (C A.gamma)*KT (D.gj 2)*A.DED B*A.AY2/(A.BAv B*A.Ow.next))^2*
   (KT (D.gj 1)/KT LY*data.direction):=by
  rw[<-a,A6U,Ym.AFC.S,data.det,Zm,map_pow,mul_one,
     <-div_div,div_mul_cancel₀ _ (A.ulL B)]
 refine ⟨ext (KT e^16*KT (C A.gamma)*KT (D.gj 2)*A.DED B*A.AY2/(A.BAv B*A.Ow.next)),?_⟩
 simpa only [map_mul,map_pow] using congrArg ext h
private theorem K3 {b c:EL} (n:c^2*b≠0):
 ∂ (c^2*b)/(c^2*b)=∂ b/b:=by
 have cn:=left_ne_zero_of_mul n
 rw[ugO,Z5.uzS,zero_mul,zero_add,mul_div_mul_left _ _ cn]
theorem Rqp (data:A.AFC B r) (e:K[X]) (Zm:B.den=e^(2^5)):
 ∂ (ext (A6U data)*ext (A.AHp B)*ext (KT A.Y))/
   (ext (A6U data)*ext (A.AHp B)*ext (KT A.Y))=
 ∂ (ext (KT (D.gj 1)/KT LY)*ext data.direction)/
   (ext (KT (D.gj 1)/KT LY)*ext data.direction):=by
 obtain ⟨c,h⟩:=Rqq data e Zm
 rw[h]
 apply K3
 rw[<-h]
 exact mul_ne_zero (mul_ne_zero (u39 data) (AWI (A.ulL B)))
   (At2 (uic A.Ow.coprime).ne_zero)
theorem IEs (data:A.AFC B r) (e:K[X]) (Zm:B.den=e^(2^5)):
 ∂ (ext (A6U data))/ext (A6U data)+(ext (A.BGx B))^4/
   ((ext (KT (C A.gamma)))^4*ext (A.AHp B)*ext (KT A.Y))=
 ∂ (ext (KT (D.gj 1)/KT LY)*ext data.direction)/
   (ext (KT (D.gj 1)/KT LY)*ext data.direction):=
 (MwA data).symm.trans (Rqp data e Zm)
end
end ProximityPrize.SubmissionBinaryLower.T60
