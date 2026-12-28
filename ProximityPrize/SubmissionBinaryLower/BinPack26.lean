import ProximityPrize.SubmissionBinaryLower.BinPack25
import ProximityPrize.SubmissionBinaryLower.BinPack07
import ProximityPrize.SubmissionBinaryLower.AuxCaps70
import ProximityPrize.SubmissionBinaryLower.BinPack24
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
section
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 2300000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D y c H E : ℤ} {j:ℕ}
end ProximityPrize.SubmissionBinaryLower.T60
end
section
namespace ProximityPrize.SubmissionBinaryLower.T60

/-- Finite place restrictions for the differentiated quotient.
The three orders come from the two summands and their sum. -/
def ush (i r e w g a z u D χ : ℤ) : Prop :=
 ∃ xx y₀:ℤ, 0≤xx ∧ 2*xx≤r+i ∧ 0≤y₀ ∧ y₀≤1 ∧
  χ%2=0 ∧ -xx-1≤χ ∧ (0<xx → xx<g → xx%2=1 → χ= -xx-1) ∧
  let ds:=z+a+2*g-w-r+4*xx-e-y₀
  ((D+u=ds ∧ D+u≤χ+g) ∨ (χ+g=D+u ∧ D+u≤ds) ∨ (χ+g=ds ∧ ds≤D+u))

end ProximityPrize.SubmissionBinaryLower.T60
end
section
set_option maxHeartbeats 3700000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl

def uAn2 (H y m:ℤ):Prop :=
 (H=16) ∨
   (H=32 ∧ y≤18560 ∧ 3*m≤17408+1*y) ∨
   (H=32 ∧ 18624≤y) ∨
   (H=64 ∧ y≤2560) ∨
   (H=64 ∧ 2560≤y ∧ y≤9344 ∧ 20*m≤0+11*y) ∨
   (H=64 ∧ 9472≤y ∧ y≤11904 ∧ 25*m≤0+13*y) ∨
   (H=64 ∧ 12032≤y ∧ y≤14208 ∧ 255*m≤13056+128*y) ∨
   (H=64 ∧ 14336≤y) ∨
   (H=128 ∧ 256≤y ∧ y≤8192 ∧ 5*m≤400+2*y) ∨
   (H=128 ∧ 8448≤y) ∨
   (H=256 ∧ 512≤y ∧ y≤3584 ∧ 3*m≤0+1*y) ∨
   (H=256 ∧ 4096≤y) ∨
   (H=512 ∧ 1024≤y ∧ y≤3072 ∧ 8*m≤y-1016) ∨
   (H=512 ∧ 4096≤y) ∨
   (H=1024 ∧ 2048≤y ∧ y≤2048 ∧ 1*m≤1+0*y) ∨
   (1024≤H ∧ 4096≤y)
structure EdgeLedger70 (x:ℕ→ℚ) (h H y m:ℤ) (db dp:ℕ) (fund:ℚ) : Prop where
 due: ∀ q:EdgeRate70,q.Good h →
   ∃ i b v k r e w g a z0 c d bn:ℤ,∃ z:ℚ,
   Account x z i b v k r e w g a z0 c ∧
   d≤ -h ∧
   8*(bn:ℚ)≤6*(x 18-x 19)+yDegree x ∧
   q.due db dp≤q.k*k+q.r*(2*r+e)+q.e*e+q.g*g+q.i*i+q.v*v+q.d*d+q.m*m+q.c*c+q.x*bn
 due72: ∀ (q:EdgeRate70) (p:ℤ),q.Good72 p h →
   ∃ i b v k r e w g a z0 c d bn cash:ℤ,∃ z:ℚ,
   Account x z i b v k r e w g a z0 c ∧
   d≤ -h ∧
   8*(bn:ℚ)≤6*(x 18-x 19)+yDegree x ∧
   (cash:ℚ)≤fund ∧
   q.due db dp≤q.k*k+q.r*(2*r+e)+q.e*e+q.g*g+q.i*i+q.v*v+q.d*d+q.m*m+q.c*c+q.x*bn+p*cash
 yd:(y:ℚ)=yDegree x
 hh:H=4*h
 ht:2*H≤y
 mass:m≤y

end ProximityPrize.SubmissionBinaryLower.T60
end
section
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ube ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

theorem uDdE {i r w g e q t m f c j b:ℤ}
    (h1:t=2*j+e) (h2:q=t+2*f) (h3:r=t+2*c) (h4:-i≤b)
    (h5:2*w-r≤max 0 (2*m-q)+2*i)
    (h6:f-i-(g-w)-(max 0 (q-(m+1)/2-b-i)+1)/2≤j+2*c)
    (hq:0≤q) (he:0≤e) (he1:e≤1) :
    2*w≤r+2*i ∨ w+e≤r+g+i:=by
  by_cases hs:2*w≤r+2*i
  ·exact Or.inl hs
  right
  have hm:1≤m:=by omega
  have hp:(max 0 (q-(m+1)/2-b-i)+1)/2≤q/2:=by omega
  omega

private theorem uDdF {kind:TerminalSiteKind} {n:TerminalPointNumbers}
    (p:TerminalPointRows kind n) :
    let i:=kind.lowAllowance
    let g:=n.secondNumerator
    let r:=2*n.terminalDenominator+n.finalSource
    let w:=g-n.firstDirection
    2*w≤r+2*i ∨ w+n.finalSource≤r+g+i:=by
  intro i g r w
  have sr:r=n.firstCoefficient+2*n.crossPolynomial:=by
    have h:=p.second_factor
    have z:=p.D_eq
    unfold r
    omega
  have pair:2*n.shiftedRoot=r+n.wronskianOrder-2*w:=by
    have u:=p.w_eq
    have v:=p.phi_eq
    have q:=p.wronskian
    unfold w g;omega
  have pm:n.polarOrder=n.leading+2*n.secondNumerator-2*w:=by
    have a:=p.polar_eq
    unfold w g;omega
  have nq:0≤n.wronskianOrder:=by
    have u:=p.effective_pole_nonneg
    have v:=p.effective_pole_cap
    omega
  have shift:2*w-r≤max 0 (2*n.effectivePole-n.wronskianOrder)+2*kind.lowAllowance:=by
    have h:=p.shift_cap
    have l:=p.loss
    have v:=p.phi_eq
    unfold w g
    omega
  have cost:=p.middle_plane
  unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole at cost
  rw [p.umD] at cost
  have fee : n.firstNumerator-kind.lowAllowance-(n.secondNumerator-w)-
      (max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-kind.lowAllowance)+1)/2≤n.secondCoefficient+2*n.crossPolynomial:=by
    have eq:n.secondNumerator-w=n.firstDirection:=by unfold w g;omega
    rwa [eq]
  have src:=p.second_source_simple
  exact uDdE p.second_factor p.wronskian sr p.middle_lower shift fee nq (by omega) (by omega)

theorem uBOC (data:A.TerminalData B r) (input:NativeInputs A r) (x:L) :
    let i:=ucY D x
    let e:=ord x (ext (A.terminalY B))
    let g:=ord x (ext (planeMap (A.secondG B)))
    let r:=2*ord x (ext (A.terminalD B))+e
    let w:=g-ord x (ext R)
    2*w≤r+2*i ∨ w+e≤r+g+i:=by
  obtain ⟨kind,h⟩:=ujT D input.cap x
  obtain ⟨m,p⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
    input.Tn input.norm input.width input.cap input.primitive x h
  obtain ⟨_,ai,av⟩:=h.site_values
  rw[ai]
  have hres := uDdF p
  exact hres
end
end ProximityPrize.SubmissionBinaryLower.T60
end
section
section EarlierProof
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60.Z5
open Polynomial ubQ
open scoped BigOperators Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "∂" => rationalDerivative

variable {Y₀ M U:FractionRing (Polynomial F)} {l:Nat}

lemma uDF1 (s:Split Y₀) (mn:M≠0) (dm:∂ M≠0) (sm:l<4)
 (eq:M/∂ M+Y₀/∂ Y₀=U^(2^l)) (du:∂ U≠0) :
 spatialDegree ((∂ U)^(2^l)/(M/∂ M)) ≤ 0 := by
 obtain ⟨P,W,pn,_,hd,wn,dw,e⟩:=shifted s _ sm eq du
 have an:=div_ne_zero mn dm
 have sn:M/∂ M+P≠0:=by rw[e];exact pow_ne_zero _ wn
 have deg:=ukm sn
 rw[e,udA wn,Nat.cast_pow,Nat.cast_ofNat] at deg
 have dw':∂ W≠0:=by rw[dw];exact du
 have b:=ujh W dw'
 rw[dw] at b
 have lo:=uAk0 mn dm
 rw[ufz (pow_ne_zero _ du) an,udA du,
   Nat.cast_pow,Nat.cast_ofNat]
 clear * - sm hd deg b lo
 interval_cases l <;> norm_num at * <;> omega

lemma uBDg (s:Split Y₀) (mn:M≠0) (dm:∂ M≠0) (sm:l<3)
 (eq:M/∂ M+Y₀/∂ Y₀=U^(2^l)) (du:∂ U≠0) (x:F) (h8:8∣ord x (∂ M)) :
 -(ord x M%8) ≤ ord x ((∂ U)^(2^l)/(M/∂ M)) := by
 obtain ⟨P,W,pn,reg,_,wn,dw,e⟩:=shifted s _ (by omega: l<4) eq du
 have an:=div_ne_zero mn dm
 have sn:M/∂ M+P≠0:=by rw[e];exact pow_ne_zero _ wn
 have tr:=ulG x an pn sn
 rw[e,ord_pow x wn,Nat.cast_pow,Nat.cast_ofNat] at tr
 have dw':∂ W≠0:=by rw[dw];exact du
 have b:=ugV x wn dw'
 rw[dw] at b
 have lo:=uAk3 mn dm x
 have r:=reg x
 rw[ord_div x (pow_ne_zero _ du) an,ord_pow x du,
   Nat.cast_pow,Nat.cast_ofNat]
 rw[ord_div x mn dm] at tr lo ⊢
 clear * - sm tr b lo r h8
 interval_cases l <;> norm_num at * <;> omega


variable {f:FractionRing (Polynomial F)}
lemma uDF2 (s:Split Y₀) (df:∂ f≠0) (dm:∂ (Y₀*f)≠0) (sm:l<3)
 (eq:Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀=U^(2^l)) (du:∂ U≠0) (x:F)
 (ey:0≤ord x Y₀) (eu:ord x Y₀≤1) (uy:ord x (∂ Y₀)=0) (fu:ord x f=0)
 (nh:0<ord x (f+1)) (h8:8∣ord x (∂ (Y₀*f))) :
 let y:=ord x ((∂ U)^(2^l)/(Y₀*f/∂ (Y₀*f)))
 let D:=ord x (∂ f/f)
 let e:=ord x Y₀
 ∀g:ℤ, 32∣g → D+e-4≤y ∧ (g-e≤y ∨ 2*D-g+3*e≤y):=by
 dsimp only
 intro g gd
 have mn:=mul_ne_zero s.nz (nz df)
 by_cases pos:0<ord x Y₀+ord x (∂ f/f)
 ·obtain ⟨unit,ord⟩:=uAWf s df dm x uy fu pos
  rw[eq,ord_pow x (nz du),Nat.cast_pow,Nat.cast_ofNat] at ord
  rw[ord_div x (pow_ne_zero _ du) (div_ne_zero mn dm),
     ord_pow x du,ord_div x mn dm,unit,
     ord_mul x s.nz (nz df),fu,_root_.add_zero,sub_zero,Nat.cast_pow,Nat.cast_ofNat]
  have low:=ugV x (nz du) du
  clear * - sm ord low gd
  interval_cases l <;> norm_num at * <;> omega
 have lo:=near_D df x fu
 have bound:=uBDg s mn dm sm eq du x h8
 rw[ord_mul x s.nz (nz df),fu,_root_.add_zero] at bound
 omega


def uAQw (Y₀ f:E) : Prop :=
 ∃ L:E, spatialDegree L≤0 ∧
   (∀x:F, -((ord x (Y₀*f))%8) ≤ ord x L) ∧
   (∀x:F, Near Y₀ f x →
     let D:=ord x (∂ f/f)
     let e:=ord x Y₀
     ∀g:ℤ, 32∣g → D+e-4≤ord x L ∧ (g-e≤ord x L ∨ 2*D-g+3*e≤ord x L))

def Hard72 (Y₀ f:E) : Prop :=
 ∃ W U:E, ∂ (Y₀*f)=W^8 ∧ ∂ W≠0 ∧ (Y₀*f)/∂ (Y₀*f)+Y₀/∂ Y₀=U^8 ∧ ∂ U≠0

lemma fork72 {W:E} {h:ℕ} (s:Split Y₀) (df:∂ f≠0)
 (de:∂ (Y₀*f)=W^8) (dw:∂ W≠0) (hs:h<4)
 (eq:Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀=U^(2^h)) (du:∂ U≠0) :
 uAQw Y₀ f ∨ Hard72 Y₀ f := by
 by_cases h3:h=3
 ·subst h
  exact Or.inr ⟨W,U,de,dw,eq,du⟩
 have sm:h<3:=by omega
 have wn:=nz dw
 have mn:=mul_ne_zero s.nz (nz df)
 have dm:∂ (Y₀*f)≠0:=by rw[de];exact pow_ne_zero _ wn
 have h8 (x:F):8∣ord x (∂ (Y₀*f)):=by
  rw[de,ord_pow x wn]
  norm_num
 left
 refine ⟨_,uDF1 s mn dm hs eq du,fun x=>uBDg s mn dm sm eq du x (h8 x),?_⟩
 rintro x ⟨ey,eu,uy,fu,nh⟩
 exact uDF2 s df dm sm eq du x ey eu uy fu nh (h8 x)

end ProximityPrize.SubmissionBinaryLower.T60.Z5
end EarlierProof
end
section
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ube ufC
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
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

local notation "∂" => rationalDerivative
theorem u39 (data:A.TerminalData B r):ext (rhoErrorA data)≠0:=extend_ne
  (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (plane_ne B.den_ne)
   (mul_ne_zero (pow_ne_zero _ (plane_ne (C_ne_zero.mpr A.gamma_ne))) (plane_ne D.ucc)))
   (pow_ne_zero _ data.terminalZ_ne)) data.S_ne)
   (mul_ne_zero (pow_ne_zero _ data.terminalV_ne) (A.ulL B)))

theorem uBhX (A:NativeAlphaData s p q R T) :
 ∂ (ext (planeMap A.Y))=(ext (planeMap A.layer.den))^4:=by
 have der₂ (p:K[X]):(p^2).derivative=0:=by
  rw[pow_two,derivative_mul,mul_comm (derivative p) p]
  exact CharTwo.add_self_eq_zero _
 have der₄ (p:K[X]):(p^4).derivative=0:=by rw[show (4:ℕ)=2*2 by decide,pow_mul,der₂]
 have dy₀:(alphaY (C A.eta) A.layer.num A.layer.den).derivative=A.layer.den^4:=by
  simp only[alphaY,derivative_add,derivative_mul,der₄,derivative_X,der₂,mul_zero,zero_mul,add_zero,zero_add,mul_one]
 change ∂ (ext (algebraMap K[X] E (alphaY (C A.eta) A.layer.num A.layer.den)))=_
 rw[uh8,ufU,dy₀,map_pow,map_pow]

theorem uBhS (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q) :
 ∂ (ext (A.terminalY B)*ext (planeMap A.Y))=ext (planeMap (A.cross B))^4:=by
 rw[ugO,z5dy67,uBhX]
 have h:B.den^4*A.Y+alphaY (C A.eta) B.num B.den*A.layer.den^4=(A.cross B)^4:=by
  unfold NativeAlphaData.Y NativeAlphaData.cross alphaY
  rw[show ∀x y:K[X],(x+y)^4=x^4+y^4 from fun x y=>add_pow_char_pow x y 2 2] -- split cross
  linear_combination CharTwo.two_eq_zero (R:=K[X])*B.den^4*A.layer.den^4*(Polynomial.X+(C A.eta)^2*Polynomial.X^2)
 have t:=congrArg ext (congrArg planeMap h)
 simp only [map_mul,map_add,map_pow] at t
 exact t

private theorem uCTw {a y v:EL} (an:a≠0) (yn:y≠0) (vn:v≠0) :
 ∂ (a*y*v)/(a*y*v)=∂ a/a+∂ (y*v)/(y*v):=by
 rw[mul_assoc,ugO]
 field_simp
 <;>ring

theorem uAsI (data:A.TerminalData B r) :
 ∂ (ext (rhoErrorA data)*ext (A.terminalY B)*ext (planeMap A.Y))/
   (ext (rhoErrorA data)*ext (A.terminalY B)*ext (planeMap A.Y))=
 ∂ (ext (rhoErrorA data))/ext (rhoErrorA data)+(ext (A.terminalCross B))^4/
   ((ext (planeMap (C A.gamma)))^4*ext (A.terminalY B)*ext (planeMap A.Y)):=by
 have ny:ext (planeMap A.Y)≠0:=extN5 (uic A.layer.coprime).ne_zero
 have ng:=extN5 (C_ne_zero.mpr A.gamma_ne)
 rw[uCTw (u39 data) (extend_ne (A.ulL B)) ny,
    uBhS,NativeAlphaData.terminalCross,map_mul,mul_pow,mul_assoc,
    mul_div_mul_left _ _ (pow_ne_zero 4 ng)]

private theorem uBhj {g l y k w z a v u:E} (wn:w≠0) (yn:y≠0) (vn:v≠0)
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

theorem uBhh (data:A.TerminalData B r) (e:K[X]) (dPow:B.den=e^(2^5)) :
 ∃ C₀:EL,ext (rhoErrorA data)*ext (A.terminalY B)*ext (planeMap A.Y)=
   C₀^2*(ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction):=by
 have fac:planeMap (D.gj 2)*(planeMap (D.gj 1)/planeMap Ndom)=A.layer.next^2*planeMap A.Y:=by
  rw[←mul_div_assoc,←map_mul]
  exact A.layer.factor
 have y:planeMap A.Y≠0:=plane_ne (uic A.layer.coprime).ne_zero
 have a:=uBhj (k:=A.terminalK) (u:=data.direction) (a:=planeMap (C A.gamma))
   (z:=A.terminalZ B) A.layer.next_ne y data.terminalV_ne fac (planeMap e)
 have h:rhoErrorA data*A.terminalY B*planeMap A.Y=
   (planeMap e^16*planeMap (C A.gamma)*planeMap (D.gj 2)*A.terminalZ B*A.terminalK/(A.terminalV B*A.layer.next))^2*
   (planeMap (D.gj 1)/planeMap Ndom*data.direction):=by
  rw[←a,rhoErrorA,NativeAlphaData.TerminalData.S,data.det,dPow,map_pow,mul_one,
     ←div_div,div_mul_cancel₀ _ (A.ulL B)]
 refine ⟨ext (planeMap e^16*planeMap (C A.gamma)*planeMap (D.gj 2)*A.terminalZ B*A.terminalK/(A.terminalV B*A.layer.next)),?_⟩
 simpa only [map_mul,map_pow] using congrArg ext h

private theorem uCT0 {b c:EL} (n:c^2*b≠0) :
 ∂ (c^2*b)/(c^2*b)=∂ b/b:=by
 have cn:=left_ne_zero_of_mul n
 rw[ugO,Z5.uzS,zero_mul,zero_add,mul_div_mul_left _ _ cn]

theorem uBhe (data:A.TerminalData B r) (e:K[X]) (dPow:B.den=e^(2^5)) :
 ∂ (ext (rhoErrorA data)*ext (A.terminalY B)*ext (planeMap A.Y))/
   (ext (rhoErrorA data)*ext (A.terminalY B)*ext (planeMap A.Y))=
 ∂ (ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction)/
   (ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction):=by
 obtain ⟨c,h⟩:=uBhh data e dPow
 rw[h]
 apply uCT0
 rw[←h]
 exact mul_ne_zero (mul_ne_zero (u39 data) (extend_ne (A.ulL B)))
   (extN5 (uic A.layer.coprime).ne_zero)

theorem uAsH (data:A.TerminalData B r) (e:K[X]) (dPow:B.den=e^(2^5)) :
 ∂ (ext (rhoErrorA data))/ext (rhoErrorA data)+(ext (A.terminalCross B))^4/
   ((ext (planeMap (C A.gamma)))^4*ext (A.terminalY B)*ext (planeMap A.Y))=
 ∂ (ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction)/
   (ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction):=
 (uAsI data).symm.trans (uBhe data e dPow)
end
end ProximityPrize.SubmissionBinaryLower.T60
end
section
section ProofsTZThree66
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 9500000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D y c H E : ℤ} {j:ℕ}
theorem uCHM (pol:g=0 → w≤0 ∨ 1 ≤ i ∨ 2≤ a) (src:g=0 → e=1 → i+v=0) (mid:Middle69 i v k r e w g a) (ft:Frame 3 1 i b v k r e w g a z u n D) (hf:HFlat g z u n (2*D)):
  0≤2177315864*k+640701636*r-545243405*e-768307114*w-961052454*g+7135220310*i-4317202810*b-3342168755*v+640701636*(2*D)+814183704*(if 0<g then e else 0)+480526227*(g-g%16):=by
 obtain ⟨st,an,zn,gd0,zd4,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 obtain ⟨ms,mtr,mz,ml⟩:=mid
 norm_num at ord cs gd0 zd4
 unfold HFlat at hf
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have mt:=mtr g0
  have avoid:¬(r=1 ∧ w=1):=fun p=>mz g0 p.1 p.2
  have pl:=pol g0
  have sc:=src g0
  rw[if_neg (by clear * - g0;omega : ¬0<g)]
  have h0: 0≤ i:=by clear * - ii;omega
  have h1: 0≤ i-b:=by clear * - bi;omega
  have h3: 0≤ v:=by clear * - vn;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h7: 0≤ r:=by clear * - rn;omega
  have h8: 0≤ k+i:=by clear * - ki;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h15: 0≤ D+1:=by clear * - lo;omega
  have h16: 0≤ g ∧ 0≤ -(g):=by clear * - g0;omega
  have h17: 0≤ r+i-w:=by clear * - wi;omega
  have h18: 0≤ w ∨ 0≤ k+w:=by clear * - zero;omega
  have h19: 0≤ -v ∨ 0≤ r-2 ∧ 0≤ -w:=by clear * - z3 iv ii;omega
  have h21: 0≤ 2*D+k-r+w ∨ 0≤ 2*D-k+r-w:=by clear * - zl;omega
  have h26: 0≤ g-16*(g/16) ∧ 0≤ 15+16*(g/16)-g:=by clear * - ii;omega
  have h28: 0≤ -e ∨ 0≤ -i-v:=by clear * - sc eu;omega
  by_contra! bad64
  have bad: 0≤ -1-(2177315864*k+640701636*r-545243405*e-768307114*w-961052454*g+7135220310*i-4317202810*b-3342168755*v+640701636*(2*D)+814183704*0+480526227*(16*(g/16))):=by clear * - bad64;omega
  obtain hh0|hh0:=lt_or_ge (g/16) 0
  ·linarith only[h16,h26,hh0]
  ·obtain h21|h21:=h21
   ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) 0
    ·linarith only[h11,h6,h7,hh2]
    ·obtain h19|h19:=h19
     ·linarith only[bad,h0,h1,h11,h16,h17,h19,h21,h7,h9,hh0,hh2]
     ·linarith only[bad,h0,h1,h16,h19,h21,h4,h6,h9,hh0]
   ·obtain h18|h18:=h18
    ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) 0
     ·linarith only[h11,h6,h7,hh3]
     ·obtain hh4|hh4:=lt_or_ge e 1
      ·linarith only[bad,h1,h16,h18,h21,h8,h9,hh0,hh4]
      ·obtain hh5|hh5:=lt_or_ge D 0
       ·obtain h28|h28:=h28
        ·linarith only[h28,hh4]
        ·obtain hh7|hh7:=lt_or_ge ((r-e)/2) 1
         ·linarith only[h11,h18,h21,h28,h3,h6,h8,hh5,hh7]
         ·linarith only[bad,h0,h1,h11,h15,h16,h18,h8,h9,hh0,hh4,hh7]
       ·linarith only[bad,h0,h1,h11,h16,h18,h8,h9,hh0,hh3,hh4,hh5]
    ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) 0
     ·linarith only[h11,h6,h7,hh3]
     ·obtain hh4|hh4:=lt_or_ge e 1
      ·linarith only[bad,h0,h1,h16,h18,h21,h8,h9,hh0,hh4]
      ·obtain hh5|hh5:=lt_or_ge D 0
       ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 1
        ·linarith only[h11,h18,h21,h6,hh5,hh6]
        ·linarith only[bad,h0,h1,h11,h15,h16,h18,h8,h9,hh0,hh4,hh6]
       ·linarith only[bad,h0,h1,h11,h16,h18,h8,h9,hh0,hh3,hh4,hh5]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·rw[if_pos (by clear * - ge;omega : 0<g)]
  have h0: 0≤ i:=by clear * - ii;omega
  have h1: 0≤ i-b:=by clear * - bi;omega
  have h2: 0≤ b:=by clear * - bn;omega
  have h3: 0≤ v:=by clear * - vn;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h5: 0≤ e:=by clear * - en;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h8: 0≤ k+i:=by clear * - ki;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h12: 0≤ 2*u-z-k+r-w ∧ 0≤ -(2*u-z-k+r-w):=by clear * - ord zd4;omega
  have h13: 0≤ D+u-2*(u/2):=by clear * - lo;omega
  have h14: 0≤ u-2*(u/2) ∧ 0≤ 1-u+2*(u/2):=by clear * - ii;omega
  have h15: 0≤ D+1:=by clear * - lo;omega
  have h16: 0≤ g-8:=by clear * - ge gd0;omega
  have h17: 0≤ g-8*(g/8) ∧ 0≤ -(g-8*(g/8)):=by clear * - gd0;omega
  have h18: 0≤ z ∧ 0≤ -(z):=by clear * - zz;omega
  have h19: 0≤ e-v:=by clear * - ve iv ii en;omega
  have h20: 0≤ r-g:=by clear * - gr;omega
  have h21: 0≤ w+r-2*g ∨ 0≤ r+i-2*g:=by clear * - far;omega
  have h27: 0≤ g-16*(g/16) ∧ 0≤ 15+16*(g/16)-g:=by clear * - ii;omega
  by_contra! bad64
  have bad: 0≤ -1-(2177315864*k+640701636*r-545243405*e-768307114*w-961052454*g+7135220310*i-4317202810*b-3342168755*v+640701636*(2*D)+814183704*e+480526227*(16*(g/16))):=by clear * - bad64;omega
  obtain h21|h21:=h21
  ·obtain hh1|hh1:=lt_or_ge (g/16) 0
   ·linarith only[h16,h27,hh1]
   ·obtain hh2|hh2:=lt_or_ge D 0
    ·obtain hh3|hh3:=lt_or_ge (u/2) 0
     ·obtain hh4|hh4:=lt_or_ge r 19
      ·obtain hh5|hh5:=lt_or_ge g 15
       ·obtain hh6|hh6:=lt_or_ge (g/8) 2
        ·obtain hh7|hh7:=lt_or_ge k 3
         ·linarith only[bad,h1,h15,h16,h21,h3,h5,h9,hh1,hh7]
         ·obtain hh8|hh8:=lt_or_ge r 11
          ·linarith only[h12,h14,h16,h18,h21,hh3,hh7,hh8]
          ·linarith only[bad,h0,h1,h15,h17,h19,h9,hh1,hh6,hh7,hh8]
        ·linarith only[h17,hh5,hh6]
       ·linarith only[bad,h12,h14,h15,h18,h21,h27,h3,h4,h5,h9,hh3,hh4,hh5]
      ·linarith only[bad,h0,h1,h15,h21,h27,h3,h5,h9,hh1,hh4]
     ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 9
      ·obtain hh5|hh5:=lt_or_ge k 7
       ·obtain hh6|hh6:=lt_or_ge (g/8) 2
        ·obtain hh7|hh7:=lt_or_ge ((r-e)/2) 5
         ·obtain hh8|hh8:=lt_or_ge k 4
          ·obtain hh9|hh9:=lt_or_ge i 1
           ·linarith only[h12,h13,h16,h18,h2,h21,h3,h9,hh2,hh3,hh8,hh9]
           ·obtain hh10|hh10:=lt_or_ge b 1
            ·linarith only[bad,h15,h20,h21,h3,h5,h9,hh1,hh10,hh9]
            ·obtain hh11|hh11:=lt_or_ge u 2
             ·obtain hh12|hh12:=lt_or_ge r 9
              ·linarith only[h12,h16,h18,h21,h3,h4,h9,hh10,hh11,hh12]
              ·linarith only[bad,h1,h11,h12,h13,h15,h17,h18,h3,h9,hh1,hh12,hh3,hh6,hh7,hh9]
             ·linarith only[h12,h16,h18,h20,h3,h4,h9,hh10,hh11,hh8]
          ·obtain hh9|hh9:=lt_or_ge r 9
           ·obtain hh11|hh11:=lt_or_ge (u/2) 1
            ·linarith only[h12,h14,h16,h18,h21,hh11,hh8,hh9]
            ·obtain hh13|hh13:=lt_or_ge k 5
             ·linarith only[bad,h1,h12,h13,h16,h18,h20,h3,h5,h9,hh1,hh11,hh13]
             ·obtain hh14|hh14:=lt_or_ge ((r-e)/2) 4
              ·linarith only[h11,h16,h20,h6,hh14]
              ·obtain hh15|hh15:=lt_or_ge (u/2) 2
               ·linarith only[bad,h0,h1,h11,h12,h14,h15,h18,h19,h20,hh1,hh13,hh14,hh15,hh9]
               ·linarith only[bad,h0,h1,h12,h13,h15,h18,h20,h3,h5,h9,hh1,hh15,hh9]
           ·obtain hh10|hh10:=lt_or_ge v 1
            ·obtain hh11|hh11:=lt_or_ge (u/2) 1
             ·linarith only[bad,h0,h1,h11,h12,h14,h15,h18,h21,h6,hh1,hh10,hh11,hh7,hh8]
             ·linarith only[bad,h0,h1,h11,h12,h13,h15,h17,h18,h3,h9,hh1,hh11,hh6,hh7,hh9]
            ·linarith only[bad,h0,h1,h15,h17,h19,h21,h9,hh1,hh10,hh6,hh9]
         ·linarith only[bad,h0,h1,h11,h12,h13,h15,h17,h18,h3,h5,h9,hh1,hh3,hh6,hh7]
        ·linarith only[bad,h1,h11,h15,h17,h21,h27,h3,h4,h9,hh4,hh5,hh6]
       ·obtain hh7|hh7:=lt_or_ge (g/8) 2
        ·linarith only[bad,h0,h1,h15,h17,h19,h20,h9,hh1,hh5,hh7]
        ·obtain hh8|hh8:=lt_or_ge (g/16) 1
         ·linarith only[h17,h27,hh7,hh8]
         ·linarith only[bad,h0,h1,h15,h20,h21,h3,h5,h9,hh8]
      ·obtain hh5|hh5:=lt_or_ge (g/16) 1
       ·linarith only[bad,h0,h1,h11,h12,h13,h15,h18,h27,h3,h5,h9,hh3,hh4,hh5]
       ·linarith only[bad,h0,h1,h15,h20,h21,h3,h5,h9,hh5]
    ·linarith only[bad,h0,h1,h20,h21,h3,h5,h9,hh1,hh2]
  ·obtain hh1|hh1:=lt_or_ge (g/16) 0
   ·linarith only[h16,h27,hh1]
   ·linarith only[bad,h1,h15,h16,h19,h21,h8,h9,hh1]
 ·rw[if_pos (by clear * - ge;omega : 0<g)]
  have h0: 0≤ i:=by clear * - ii;omega
  have h1: 0≤ i-b:=by clear * - bi;omega
  have h2: 0≤ b:=by clear * - bn;omega
  have h3: 0≤ v:=by clear * - vn;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h5: 0≤ e:=by clear * - en;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h7: 0≤ r:=by clear * - rn;omega
  have h8: 0≤ k+i:=by clear * - ki;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h10: 0≤ a:=by clear * - an;omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h16: 0≤ g-8:=by clear * - ge gd0;omega
  have h17: 0≤ g-8*(g/8) ∧ 0≤ -(g-8*(g/8)):=by clear * - gd0;omega
  have h19: 0≤ e-v:=by clear * - ve iv ii en;omega
  have h20: 0≤ k-r+w ∧ 0≤ -(k-r+w):=by clear * - kn;omega
  have h24: 0≤ 2*n-a-2*g+w+r ∨ 0≤ 4*n-2*g+r+i:=by clear * - nv0;omega
  have h25: 0≤ r+i-g+2*D:=by clear * - lg;omega
  have h26: 0≤ D:=by clear * - lo un;omega
  have h29: 0≤ g-16*(g/16) ∧ 0≤ 15+16*(g/16)-g:=by clear * - ii;omega
  have h30: 0≤ g-9 ∨ 0≤ D-2:=by clear * - hf zz un np ge gd0;omega
  have h31: 0≤ g-9 ∨ 0≤ 3-n ∨ 0≤ D-6:=by clear * - hf zz un np ge gd0;omega
  by_contra! bad64
  have bad: 0≤ -1-(2177315864*k+640701636*r-545243405*e-768307114*w-961052454*g+7135220310*i-4317202810*b-3342168755*v+640701636*(2*D)+814183704*e+480526227*(16*(g/16))):=by clear * - bad64;omega
  obtain h24|h24:=h24
  ·obtain h31|h31|h31:=h31
   ·obtain hh2|hh2:=lt_or_ge (g/8) 2
    ·linarith only[h17,h31,hh2]
    ·obtain hh3|hh3:=lt_or_ge (g/16) 1
     ·linarith only[h17,h29,hh2,hh3]
     ·obtain hh4|hh4:=lt_or_ge g 25
      ·linarith only[bad,h0,h1,h20,h25,h5,h7,h8,h9,hh3,hh4]
      ·obtain hh5|hh5:=lt_or_ge (g/8) 4
       ·linarith only[h17,hh4,hh5]
       ·obtain hh6|hh6:=lt_or_ge (g/16) 2
        ·linarith only[h17,h29,hh5,hh6]
        ·linarith only[bad,h0,h1,h20,h25,h29,h5,h7,h8,h9,hh6]
   ·obtain hh2|hh2:=lt_or_ge (g/16) 0
    ·linarith only[h16,h29,hh2]
    ·obtain h30|h30:=h30
     ·obtain hh4|hh4:=lt_or_ge (g/8) 2
      ·linarith only[h17,h30,hh4]
      ·obtain hh6|hh6:=lt_or_ge (g/16) 1
       ·linarith only[h17,h29,hh4,hh6]
       ·linarith only[bad,h0,h1,h10,h20,h24,h25,h29,h3,h31,h5,h9,hh6]
     ·linarith only[bad,h0,h1,h10,h16,h20,h24,h3,h30,h31,h5,h9,hh2]
   ·obtain hh2|hh2:=lt_or_ge (g/16) 0
    ·linarith only[h16,h29,hh2]
    ·obtain hh3|hh3:=lt_or_ge g 9
     ·linarith only[bad,h0,h1,h19,h31,h7,h8,h9,hh2,hh3]
     ·obtain hh4|hh4:=lt_or_ge (g/8) 2
      ·linarith only[h17,hh3,hh4]
      ·obtain hh5|hh5:=lt_or_ge (g/16) 1
       ·linarith only[h17,h29,hh4,hh5]
       ·obtain hh6|hh6:=lt_or_ge g 25
        ·linarith only[bad,h0,h1,h20,h25,h5,h7,h8,h9,hh5,hh6]
        ·obtain hh7|hh7:=lt_or_ge (g/8) 4
         ·linarith only[h17,hh6,hh7]
         ·obtain hh8|hh8:=lt_or_ge (g/16) 2
          ·linarith only[h17,h29,hh7,hh8]
          ·linarith only[bad,h0,h1,h20,h25,h29,h5,h7,h8,h9,hh8]
  ·obtain h31|h31|h31:=h31
   ·obtain hh2|hh2:=lt_or_ge (g/8) 2
    ·linarith only[h17,h31,hh2]
    ·obtain hh3|hh3:=lt_or_ge (g/16) 1
     ·linarith only[h17,h29,hh2,hh3]
     ·obtain hh4|hh4:=lt_or_ge g 25
      ·linarith only[bad,h0,h1,h20,h25,h5,h7,h8,h9,hh3,hh4]
      ·obtain hh5|hh5:=lt_or_ge (g/8) 4
       ·linarith only[h17,hh4,hh5]
       ·obtain hh6|hh6:=lt_or_ge (g/16) 2
        ·linarith only[h17,h29,hh5,hh6]
        ·linarith only[bad,h0,h1,h20,h25,h29,h5,h7,h8,h9,hh6]
   ·obtain hh2|hh2:=lt_or_ge (g/16) 0
    ·linarith only[h16,h29,hh2]
    ·obtain hh3|hh3:=lt_or_ge k 1
     ·linarith only[bad,h16,h20,h24,h25,h3,h31,h4,h5,h9,hh2,hh3]
     ·obtain hh4|hh4:=lt_or_ge r 4
      ·linarith only[bad,h1,h16,h19,h20,h24,h25,h31,h4,hh2,hh3,hh4]
      ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 2
       ·linarith only[h11,h6,hh4,hh5]
       ·obtain hh6|hh6:=lt_or_ge k 2
        ·obtain hh7|hh7:=lt_or_ge i 1
         ·linarith only[h2,h20,h3,h9,hh4,hh6,hh7]
         ·obtain hh9|hh9:=lt_or_ge b 1
          ·linarith only[bad,h20,h24,h25,h3,h31,h5,h9,hh2,hh3,hh7,hh9]
          ·obtain hh10|hh10:=lt_or_ge (g/8) 2
           ·obtain h30|h30:=h30
            ·linarith only[h17,h30,hh10]
            ·linarith only[bad,h1,h17,h19,h20,h30,h4,h9,hh10,hh2,hh3,hh7]
           ·linarith only[h17,h20,h24,h3,h31,h4,h9,hh10,hh6,hh9]
        ·obtain hh7|hh7:=lt_or_ge r 5
         ·linarith only[bad,h0,h1,h11,h19,h20,h24,h25,h31,hh2,hh5,hh6,hh7]
         ·obtain h30|h30:=h30
          ·obtain hh10|hh10:=lt_or_ge (g/8) 2
           ·linarith only[h17,h30,hh10]
           ·linarith only[bad,h1,h17,h20,h24,h26,h29,h3,h31,h5,h9,hh10]
          ·obtain hh10|hh10:=lt_or_ge (g/8) 2
           ·obtain hh11|hh11:=lt_or_ge v 1
            ·linarith only[bad,h0,h1,h17,h19,h20,h30,h9,hh10,hh11,hh2,hh6]
            ·linarith only[bad,h0,h1,h17,h19,h20,h30,h9,hh10,hh11,hh2,hh7]
           ·linarith only[bad,h1,h17,h20,h24,h29,h3,h30,h31,h5,h9,hh10]
   ·obtain hh2|hh2:=lt_or_ge (g/16) 0
    ·linarith only[h16,h29,hh2]
    ·obtain hh3|hh3:=lt_or_ge g 9
     ·linarith only[bad,h0,h1,h19,h31,h7,h8,h9,hh2,hh3]
     ·obtain hh4|hh4:=lt_or_ge (g/8) 2
      ·linarith only[h17,hh3,hh4]
      ·obtain hh5|hh5:=lt_or_ge (g/16) 1
       ·linarith only[h17,h29,hh4,hh5]
       ·obtain hh6|hh6:=lt_or_ge g 25
        ·linarith only[bad,h0,h1,h20,h25,h5,h7,h8,h9,hh5,hh6]
        ·obtain hh7|hh7:=lt_or_ge (g/8) 4
         ·linarith only[h17,hh6,hh7]
         ·obtain hh8|hh8:=lt_or_ge (g/16) 2
          ·linarith only[h17,h29,hh7,hh8]
          ·linarith only[bad,h0,h1,h20,h25,h29,h5,h7,h8,h9,hh8]
 ·rw[if_pos (by clear * - ge;omega : 0<g)]
  have h0: 0≤ i:=by clear * - ii;omega
  have h1: 0≤ i-b:=by clear * - bi;omega
  have h2: 0≤ b:=by clear * - bn;omega
  have h3: 0≤ v:=by clear * - vn;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h5: 0≤ e:=by clear * - en;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h10: 0≤ a:=by clear * - an;omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h12: 0≤ 2*u-z-k+r-w ∧ 0≤ -(2*u-z-k+r-w):=by clear * - ord zd4;omega
  have h13: 0≤ D+u-2*(u/2):=by clear * - lo;omega
  have h14: 0≤ u-2*(u/2) ∧ 0≤ 1-u+2*(u/2):=by clear * - ii;omega
  have h15: 0≤ D+1:=by clear * - lo;omega
  have h16: 0≤ g-8:=by clear * - ge gd0;omega
  have h17: 0≤ g-8*(g/8) ∧ 0≤ -(g-8*(g/8)):=by clear * - gd0;omega
  have h18: 0≤ z ∧ 0≤ -(z):=by clear * - zz;omega
  have h19: 0≤ e-v:=by clear * - ve iv ii en;omega
  have h20: 0≤ w-2*g-a+r ∧ 0≤ -(w-2*g-a+r):=by clear * - wm;omega
  have h21: 0≤ 2*r+i-4*v-w:=by clear * - wv;omega
  have h22: 0≤ 4*g+4*r-2*e+5*i+2-5*w:=by clear * - wp;omega
  have h23: 0≤ -v ∨ 0≤ a-1 ∧ 0≤ 1-a:=by clear * - va iv ii;omega
  have h26: 0≤ g-16*(g/16) ∧ 0≤ 15+16*(g/16)-g:=by clear * - ii;omega
  by_contra! bad64
  have bad: 0≤ -1-(2177315864*k+640701636*r-545243405*e-768307114*w-961052454*g+7135220310*i-4317202810*b-3342168755*v+640701636*(2*D)+814183704*e+480526227*(16*(g/16))):=by clear * - bad64;omega
  obtain hh0|hh0:=lt_or_ge (g/16) 0
  ·linarith only[h16,h26,hh0]
  ·obtain hh1|hh1:=lt_or_ge (u/2) 0
   ·obtain hh2|hh2:=lt_or_ge r 19
    ·obtain hh3|hh3:=lt_or_ge k 6
     ·obtain hh4|hh4:=lt_or_ge g 14
      ·obtain hh5|hh5:=lt_or_ge (g/8) 2
       ·obtain hh6|hh6:=lt_or_ge k 3
        ·linarith only[bad,h1,h10,h15,h16,h20,h3,h5,h9,hh0,hh6]
        ·obtain h23|h23:=h23
         ·linarith only[bad,h0,h1,h12,h14,h15,h17,h18,h19,h23,h9,hh0,hh1,hh5,hh6]
         ·linarith only[bad,h0,h1,h12,h14,h15,h16,h18,h20,h23,h3,h5,h9,hh0,hh1]
       ·linarith only[h17,hh4,hh5]
      ·linarith only[bad,h1,h10,h15,h20,h3,h5,h9,hh0,hh3,hh4]
     ·linarith only[bad,h0,h1,h10,h12,h14,h15,h18,h19,h20,h9,hh0,hh1,hh2,hh3]
    ·linarith only[bad,h0,h1,h10,h15,h20,h26,h3,h5,h9,hh0,hh2]
   ·obtain hh2|hh2:=lt_or_ge u 1
    ·linarith only[bad,h0,h1,h10,h12,h13,h16,h18,h20,h3,h5,h9,hh0,hh1,hh2]
    ·obtain hh3|hh3:=lt_or_ge D 0
     ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 9
      ·obtain hh5|hh5:=lt_or_ge (g/8) 2
       ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 5
        ·obtain hh7|hh7:=lt_or_ge r 9
         ·obtain hh8|hh8:=lt_or_ge u 2
          ·linarith only[bad,h10,h12,h15,h16,h18,h20,h3,h4,h5,h9,hh0,hh7,hh8]
          ·obtain hh9|hh9:=lt_or_ge (u/2) 1
           ·linarith only[h14,hh8,hh9]
           ·obtain h23|h23:=h23
            ·obtain hh12|hh12:=lt_or_ge k 4
             ·linarith only[bad,h10,h12,h13,h16,h18,h20,h3,h4,h5,h9,hh0,hh12,hh3,hh9]
             ·obtain hh13|hh13:=lt_or_ge ((r-e)/2) 4
              ·obtain hh14|hh14:=lt_or_ge i 1
               ·obtain hh15|hh15:=lt_or_ge u 4
                ·linarith only[h10,h11,h12,h16,h18,h2,h20,h3,h6,h9,hh13,hh14,hh15]
                ·obtain hh16|hh16:=lt_or_ge (u/2) 2
                 ·linarith only[h14,hh15,hh16]
                 ·obtain hh17|hh17:=lt_or_ge r 6
                  ·linarith only[h10,h16,h20,h21,h3,hh14,hh17]
                  ·obtain hh18|hh18:=lt_or_ge k 6
                   ·linarith only[h12,h13,h18,h2,h3,h9,hh14,hh16,hh17,hh18,hh3]
                   ·obtain hh19|hh19:=lt_or_ge (u/2) 3
                    ·linarith only[bad,h0,h1,h10,h11,h12,h14,h15,h17,h18,h20,h23,hh0,hh13,hh18,hh19,hh5]
                    ·linarith only[bad,h1,h11,h12,h13,h17,h18,h19,h21,h22,hh0,hh13,hh14,hh19,hh3,hh5]
               ·obtain hh15|hh15:=lt_or_ge w 10
                ·linarith only[bad,h1,h10,h11,h15,h16,h20,h23,hh0,hh12,hh13,hh14,hh15]
                ·obtain hh16|hh16:=lt_or_ge b 1
                 ·linarith only[bad,h10,h15,h17,h20,h21,h3,h5,h9,hh0,hh14,hh16,hh5]
                 ·obtain hh17|hh17:=lt_or_ge k 6
                  ·obtain hh18|hh18:=lt_or_ge u 6
                   ·obtain hh19|hh19:=lt_or_ge r 6
                    ·linarith only[h10,h12,h16,h18,h20,h3,h4,h9,hh16,hh18,hh19]
                    ·obtain hh21|hh21:=lt_or_ge a 3
                     ·obtain hh22|hh22:=lt_or_ge w 12
                      ·obtain hh23|hh23:=lt_or_ge (u/2) 2
                       ·linarith only[h11,h12,h14,h18,h6,hh12,hh13,hh15,hh23]
                       ·linarith only[bad,h1,h12,h13,h17,h18,h19,h23,hh0,hh14,hh19,hh22,hh23,hh3,hh5]
                      ·linarith only[h12,h17,h18,h20,h3,h4,h9,hh16,hh18,hh21,hh22,hh5]
                     ·linarith only[bad,h1,h11,h12,h15,h16,h18,h20,h3,h9,hh0,hh13,hh14,hh18,hh21]
                   ·linarith only[h12,h18,h21,h3,h4,h9,hh16,hh17,hh18]
                  ·linarith only[bad,h1,h15,h17,h19,h21,h22,h23,hh0,hh14,hh17,hh5]
              ·obtain hh14|hh14:=lt_or_ge i 1
               ·obtain hh15|hh15:=lt_or_ge k 5
                ·linarith only[h11,h12,h13,h18,h2,h3,h5,h9,hh13,hh14,hh15,hh3,hh9]
                ·obtain hh16|hh16:=lt_or_ge (u/2) 2
                 ·linarith only[bad,h0,h1,h12,h14,h15,h17,h18,h19,h23,hh0,hh15,hh16,hh5,hh7]
                 ·linarith only[bad,h0,h1,h11,h12,h13,h15,h17,h18,h3,h5,h9,hh0,hh13,hh16,hh5]
               ·linarith only[bad,h1,h11,h15,h17,h19,h5,h9,hh0,hh12,hh13,hh14,hh5]
            ·obtain hh12|hh12:=lt_or_ge v 1
             ·obtain hh13|hh13:=lt_or_ge w 10
              ·linarith only[bad,h0,h1,h12,h13,h16,h18,h19,h20,h23,hh0,hh12,hh13,hh3,hh9]
              ·obtain hh14|hh14:=lt_or_ge r 6
               ·linarith only[h16,h20,h21,h23,h3,h4,hh14]
               ·obtain hh16|hh16:=lt_or_ge k 7
                ·obtain hh17|hh17:=lt_or_ge u 6
                 ·obtain hh18|hh18:=lt_or_ge (u/2) 2
                  ·linarith only[bad,h12,h14,h15,h17,h18,h20,h23,h3,h4,h5,h9,hh0,hh13,hh18,hh5]
                  ·obtain hh19|hh19:=lt_or_ge i 1
                   ·obtain hh20|hh20:=lt_or_ge r 7
                    ·linarith only[h12,h16,h18,h2,h20,h23,h3,h9,hh17,hh19,hh20]
                    ·linarith only[h12,h13,h17,h18,h20,h23,hh16,hh18,hh20,hh3,hh5]
                   ·linarith only[bad,h1,h12,h13,h17,h18,h19,h20,h23,hh0,hh12,hh14,hh18,hh19,hh3,hh5]
                 ·linarith only[h12,h17,h18,h20,h23,hh14,hh16,hh17,hh5]
                ·linarith only[bad,h0,h1,h15,h17,h19,h20,h23,hh0,hh12,hh14,hh16,hh5]
             ·linarith only[bad,h0,h1,h15,h17,h19,h20,h21,h23,h9,hh0,hh12,hh5]
         ·obtain hh8|hh8:=lt_or_ge v 1
          ·obtain hh10|hh10:=lt_or_ge k 4
           ·linarith only[bad,h1,h11,h12,h15,h17,h18,h3,h9,hh0,hh10,hh2,hh5,hh6,hh7]
           ·obtain hh11|hh11:=lt_or_ge (u/2) 1
            ·linarith only[bad,h0,h1,h10,h11,h12,h14,h15,h17,h18,h20,hh0,hh10,hh11,hh5,hh6,hh8]
            ·linarith only[bad,h0,h1,h11,h12,h13,h15,h17,h18,h3,h9,hh0,hh11,hh5,hh6,hh7]
          ·linarith only[bad,h0,h1,h10,h15,h17,h19,h20,h9,hh0,hh5,hh7,hh8]
        ·linarith only[bad,h0,h1,h11,h12,h15,h17,h18,h3,h5,h9,hh0,hh2,hh5,hh6]
       ·obtain hh6|hh6:=lt_or_ge (g/16) 1
        ·linarith only[h17,h26,hh5,hh6]
        ·linarith only[bad,h0,h1,h10,h11,h15,h20,h22,h3,h5,h9,hh4,hh6]
      ·obtain hh5|hh5:=lt_or_ge (g/16) 1
       ·linarith only[bad,h0,h1,h11,h12,h15,h18,h26,h3,h5,h9,hh2,hh4,hh5]
       ·linarith only[bad,h0,h1,h10,h15,h20,h22,h26,h3,h5,h9,hh5]
     ·obtain hh4|hh4:=lt_or_ge r 15
      ·obtain hh5|hh5:=lt_or_ge u 4
       ·obtain hh6|hh6:=lt_or_ge r 12
        ·obtain hh8|hh8:=lt_or_ge u 3
         ·linarith only[bad,h0,h1,h10,h12,h16,h18,h20,h3,h5,h9,hh0,hh3,hh8]
         ·obtain hh9|hh9:=lt_or_ge i 1
          ·obtain hh10|hh10:=lt_or_ge k 5
           ·linarith only[h10,h12,h16,h18,h2,h20,h3,h9,hh10,hh8,hh9]
           ·obtain hh11|hh11:=lt_or_ge (g/8) 2
            ·linarith only[bad,h0,h1,h10,h12,h17,h18,h19,h20,h9,hh0,hh10,hh11,hh3,hh5]
            ·linarith only[h10,h12,h17,h18,h2,h20,h3,h9,hh11,hh5,hh6,hh9]
          ·linarith only[bad,h1,h10,h12,h16,h18,h20,h3,h5,h9,hh0,hh3,hh5,hh9]
        ·linarith only[bad,h0,h1,h10,h12,h18,h20,h3,h5,h9,hh0,hh3,hh5,hh6]
       ·obtain hh7|hh7:=lt_or_ge g 15
        ·obtain hh8|hh8:=lt_or_ge (g/8) 2
         ·obtain hh9|hh9:=lt_or_ge k 5
          ·linarith only[bad,h1,h10,h16,h20,h3,h5,h9,hh0,hh3,hh9]
          ·obtain hh10|hh10:=lt_or_ge v 1
           ·obtain hh11|hh11:=lt_or_ge r 7
            ·obtain hh12|hh12:=lt_or_ge u 5
             ·linarith only[h10,h12,h16,h18,h20,hh11,hh12,hh9]
             ·obtain hh13|hh13:=lt_or_ge i 1
              ·obtain hh14|hh14:=lt_or_ge k 6
               ·linarith only[h10,h12,h16,h18,h2,h20,h3,h9,hh12,hh13,hh14]
               ·linarith only[bad,h0,h1,h17,h19,h21,h22,hh0,hh10,hh14,hh3,hh8]
              ·linarith only[bad,h1,h17,h19,h21,h9,hh0,hh13,hh3,hh8,hh9]
            ·linarith only[bad,h0,h1,h12,h17,h18,h5,h9,hh0,hh11,hh3,hh5,hh8,hh9]
           ·linarith only[bad,h0,h1,h10,h17,h19,h20,h21,h9,hh0,hh10,hh3,hh8]
         ·linarith only[h17,hh7,hh8]
        ·obtain hh8|hh8:=lt_or_ge (g/8) 2
         ·linarith only[h17,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge (g/16) 1
          ·linarith only[h17,h26,hh8,hh9]
          ·linarith only[bad,h0,h1,h10,h20,h22,h3,h5,h9,hh3,hh4,hh9]
      ·linarith only[bad,h0,h1,h10,h20,h26,h3,h5,h9,hh0,hh3,hh4]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTZThree66
end
