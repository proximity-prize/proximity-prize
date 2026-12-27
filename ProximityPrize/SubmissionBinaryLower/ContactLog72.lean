import ProximityPrize.SubmissionBinaryLower.TZ5Locator67
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
section
open B6430Wall1R B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 2300000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

local notation "∂" => rationalDerivative
theorem contactNonzero72 (data:A.TerminalData B r):ext (rhoErrorA data)≠0:=extend_ne
  (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (plane_ne B.den_ne)
   (mul_ne_zero (pow_ne_zero _ (plane_ne (C_ne_zero.mpr A.gamma_ne))) (plane_ne D.g2_ne_zero)))
   (pow_ne_zero _ data.terminalZ_ne)) data.S_ne)
   (mul_ne_zero (pow_ne_zero _ data.terminalV_ne) (A.terminalY_ne B)))

theorem contactFirst72 (A:NativeAlphaData s p q R T) :
 ∂ (ext (planeMap A.Y))=(ext (planeMap A.layer.den))^4:=by
 have der₂ (p:K[X]):(p^2).derivative=0:=by
  rw[pow_two,derivative_mul,mul_comm (derivative p) p]
  exact CharTwo.add_self_eq_zero _
 have der₄ (p:K[X]):(p^4).derivative=0:=by rw[show (4:ℕ)=2*2 by decide,pow_mul,der₂]
 have dy₀:(alphaY (C A.eta) A.layer.num A.layer.den).derivative=A.layer.den^4:=by
  simp only[alphaY,derivative_add,derivative_mul,der₄,derivative_X,der₂,mul_zero,zero_mul,add_zero,zero_add,mul_one]
 change ∂ (ext (algebraMap K[X] E (alphaY (C A.eta) A.layer.num A.layer.den)))=_
 rw[rationalDerivative_extend,rationalDerivative_algebraMap,dy₀,map_pow,map_pow]

theorem contactCross72 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q) :
 ∂ (ext (A.terminalY B)*ext (planeMap A.Y))=ext (planeMap (A.cross B))^4:=by
 rw[rationalDerivative_mul,z5dy67,contactFirst72]
 have h:B.den^4*A.Y+alphaY (C A.eta) B.num B.den*A.layer.den^4=(A.cross B)^4:=by
  unfold NativeAlphaData.Y NativeAlphaData.cross alphaY
  rw[show ∀x y:K[X],(x+y)^4=x^4+y^4 from fun x y=>add_pow_char_pow x y 2 2] -- split cross
  linear_combination CharTwo.two_eq_zero (R:=K[X])*B.den^4*A.layer.den^4*(Polynomial.X+(C A.eta)^2*Polynomial.X^2)
 have t:=congrArg ext (congrArg planeMap h)
 simp only [map_mul,map_add,map_pow] at t
 exact t

private theorem log_mul_three72 {a y v:EL} (an:a≠0) (yn:y≠0) (vn:v≠0) :
 ∂ (a*y*v)/(a*y*v)=∂ a/a+∂ (y*v)/(y*v):=by
 rw[mul_assoc,rationalDerivative_mul]
 field_simp
 <;>ring

theorem contactLogCross72 (data:A.TerminalData B r) :
 ∂ (ext (rhoErrorA data)*ext (A.terminalY B)*ext (planeMap A.Y))/
   (ext (rhoErrorA data)*ext (A.terminalY B)*ext (planeMap A.Y))=
 ∂ (ext (rhoErrorA data))/ext (rhoErrorA data)+(ext (A.terminalCross B))^4/
   ((ext (planeMap (C A.gamma)))^4*ext (A.terminalY B)*ext (planeMap A.Y)):=by
 have ny:ext (planeMap A.Y)≠0:=extN5 (alphaY_separable A.layer.coprime).ne_zero
 have ng:=extN5 (C_ne_zero.mpr A.gamma_ne)
 rw[log_mul_three72 (contactNonzero72 data) (extend_ne (A.terminalY_ne B)) ny,
    contactCross72,NativeAlphaData.terminalCross,map_mul,mul_pow,mul_assoc,
    mul_div_mul_left _ _ (pow_ne_zero 4 ng)]

private theorem contact_rec72 {g l y k w z a v u:E} (wn:w≠0) (yn:y≠0) (vn:v≠0)
 (fac:g*l=w^2*y) (e:E) :
 (e^(2^5)*(a^2*g)*z^2*(k^2*u)/(v^2*(1:E)))*y=
  (e^16*a*g*z*k/(v*w))^2*(l*u):=by
 rw[mul_one,div_mul_eq_mul_div]
 have al:g*y=g^2*l/w^2:=by
  rw[eq_div_iff (pow_ne_zero 2 wn)]
  linear_combination -g*fac
 rw[show e^(2^5)*(a^2*g)*z^2*(k^2*u)*y=e^32*a^2*z^2*k^2*u*(g*y) by norm_num;ring,al]
 field_simp
 <;>ring

theorem contactProduct72 (data:A.TerminalData B r) (e:K[X]) (dPow:B.den=e^(2^5)) :
 ∃ C₀:EL,ext (rhoErrorA data)*ext (A.terminalY B)*ext (planeMap A.Y)=
   C₀^2*(ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction):=by
 have fac:planeMap (D.gj 2)*(planeMap (D.gj 1)/planeMap Ndom)=A.layer.next^2*planeMap A.Y:=by
  rw[←mul_div_assoc,←map_mul]
  exact A.layer.factor
 have y:planeMap A.Y≠0:=plane_ne (alphaY_separable A.layer.coprime).ne_zero
 have a:=contact_rec72 (k:=A.terminalK) (u:=data.direction) (a:=planeMap (C A.gamma))
   (z:=A.terminalZ B) A.layer.next_ne y data.terminalV_ne fac (planeMap e)
 have h:rhoErrorA data*A.terminalY B*planeMap A.Y=
   (planeMap e^16*planeMap (C A.gamma)*planeMap (D.gj 2)*A.terminalZ B*A.terminalK/(A.terminalV B*A.layer.next))^2*
   (planeMap (D.gj 1)/planeMap Ndom*data.direction):=by
  rw[←a,rhoErrorA,NativeAlphaData.TerminalData.S,data.det,dPow,map_pow,mul_one,
     ←div_div,div_mul_cancel₀ _ (A.terminalY_ne B)]
 refine ⟨ext (planeMap e^16*planeMap (C A.gamma)*planeMap (D.gj 2)*A.terminalZ B*A.terminalK/(A.terminalV B*A.layer.next)),?_⟩
 simpa only [map_mul,map_pow] using congrArg ext h

private theorem log_sq72 {b c:EL} (n:c^2*b≠0) :
 ∂ (c^2*b)/(c^2*b)=∂ b/b:=by
 have cn:=left_ne_zero_of_mul n
 rw[rationalDerivative_mul,Z5.square_zero,zero_mul,zero_add,mul_div_mul_left _ _ cn]

theorem contactLogDir72 (data:A.TerminalData B r) (e:K[X]) (dPow:B.den=e^(2^5)) :
 ∂ (ext (rhoErrorA data)*ext (A.terminalY B)*ext (planeMap A.Y))/
   (ext (rhoErrorA data)*ext (A.terminalY B)*ext (planeMap A.Y))=
 ∂ (ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction)/
   (ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction):=by
 obtain ⟨c,h⟩:=contactProduct72 data e dPow
 rw[h]
 apply log_sq72
 rw[←h]
 exact mul_ne_zero (mul_ne_zero (contactNonzero72 data) (extend_ne (A.terminalY_ne B)))
   (extN5 (alphaY_separable A.layer.coprime).ne_zero)

theorem contactLog72 (data:A.TerminalData B r) (e:K[X]) (dPow:B.den=e^(2^5)) :
 ∂ (ext (rhoErrorA data))/ext (rhoErrorA data)+(ext (A.terminalCross B))^4/
   ((ext (planeMap (C A.gamma)))^4*ext (A.terminalY B)*ext (planeMap A.Y))=
 ∂ (ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction)/
   (ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction):=
 (contactLogCross72 data).symm.trans (contactLogDir72 data e dPow)
end
end ProximityPrize.SubmissionBinaryLower.T60
