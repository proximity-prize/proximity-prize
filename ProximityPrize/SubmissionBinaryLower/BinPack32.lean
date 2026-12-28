import ProximityPrize.SubmissionBinaryLower.BinPack29
import ProximityPrize.SubmissionBinaryLower.BinPack25
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
section
section
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ube ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 720000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
local notation "jK" => algebraMap K L
private lemma uAHC {a:K[X]} (ha:a≠0) : planeMap a≠0 :=
 (_root_.map_ne_zero_iff planeMap (IsFractionRing.injective K[X] E)).mpr ha
private lemma uDFz {F:Type*} [Field F] [CharP F 2] {u v a b c:F}
 (an:a≠0) (bn:b≠0) (h:u*b^128=a^4*v+c^128) :
 v / b^128=(u+(c/b)^128)/a^4:=by
 have nb:=pow_ne_zero 128 bn
 rw[div_pow,div_eq_div_iff nb (pow_ne_zero 4 an),add_mul,div_mul_cancel₀ _ nb,h,
    add_assoc,CharTwo.add_self_eq_zero,add_zero,mul_comm]

theorem uDL2 (J e:K[X]) (en:e≠0) (gPow:A.secondG B=J^(2^5)) (dPow:B.den=e^(2^5)) :
 let Y₀:=ext (A.terminalY B)
 let G:=ext (planeMap J)/ext (planeMap e)
 (∃ P T:EL,P≠0 ∧ (∀x,0≤ord x P) ∧ spatialDegree P<64 ∧
     Y₀/rationalDerivative Y₀=P+(T^8)^8) ∧
 (∃ L₀:EL, G+L₀^8≠0 → 128*spatialDegree (G+L₀^8) ≤ max 1023 (spatialDegree Y₀)) := by
 intro Y₀ G
 let j₀:=ext (planeMap J)
 let e₀:=ext (planeMap e)
 let a₀:=ext (planeMap (C A.gamma))
 let y₀:=ext (A.terminalY B)
 have an:=extN5 (C_ne_zero.mpr A.gamma_ne)
 have ee:=extN5 en
 have dy:rationalDerivative y₀=e₀^128:=by
  dsimp only[y₀,e₀]
  rw[z5dy67,dPow,map_pow,map_pow,←pow_mul]
  rfl
 have loc:Ndom*B.den^4=(C A.gamma)^4*alphaY (C A.eta) B.num B.den+(A.secondG B)^4:=B.locator
 rw[gPow,dPow,←pow_mul e,←pow_mul J,show (2:ℕ)^5*4=128 from rfl] at loc
 have h:=congrArg (fun p:K[X]=>ext (planeMap p)) loc
 simp only[map_mul,map_pow,map_add] at h
 have eq:y₀/rationalDerivative y₀=(ext (planeMap Ndom)+(j₀/e₀)^128)/a₀^4:=by
  rw[dy]
  apply uDFz (a:=a₀) (b:=e₀) (c:=j₀) an ee
  dsimp only[y₀,NativeAlphaData.terminalY,j₀,a₀,e₀]
  rw[dPow]
  exact h
 constructor
 ·
  obtain ⟨low,high,pos,deg,_,rep⟩:=usP (5+1) (by omega)
  have ln:low≠0:=by intro hz;rw[hz,natDegree_zero] at pos;omega
  obtain ⟨t,ht⟩:=IsAlgClosed.exists_pow_nat_eq ((jK A.gamma)^4) (n:=2^(5+1)) (by positivity)
  let c:=algebraMap L[X] EL (C t)
  have hc:c^(2^(5+1))=a₀^4:=by
   change (algebraMap L[X] EL (C t))^_=(ext (algebraMap K[X] E (C A.gamma)))^4
   rw[extend_algebraMap,Polynomial.map_C,←map_pow,←map_pow,ht,map_pow,map_pow]
  let V:=(ext (planeMap high)+(j₀/e₀)^(2^(6-5)))/c
  refine ⟨ext (planeMap low)/a₀^4,V,div_ne_zero (extN5 ln) (pow_ne_zero 4 an),?_,?_,?_⟩
  ·intro x
   rw[ord_div x (extN5 ln) (pow_ne_zero 4 an),ord_pow x an,uiZ,ucj]
   simp
  ·rw[ufz (extN5 ln) (pow_ne_zero 4 an),udA an,
      uec jK _ (uAHC ln),uec jK _ (uAHC (C_ne_zero.mpr A.gamma_ne))]
   simp only[planeMap,spatialDegree_algebraMap,natDegree_C,Nat.cast_zero,mul_zero,sub_zero]
   norm_num at deg
   exact_mod_cast deg
  ·rw[eq,rep,map_add,map_add,map_pow,map_pow,←pow_mul V,show 8*8=(2:ℕ)^(5+1) from rfl]
   dsimp only[V]
   rw[div_pow _ c,hc,Z5.cancel_pow,←pow_mul (j₀/e₀),show (2:ℕ)^(6-5)*2^(5+1)=128 by decide,
       ←add_div,add_assoc]
 obtain ⟨low,high,pos,deg,_,rep⟩:=usP 10 (by decide)
 have ln:low≠0:=by intro hz;rw[hz,natDegree_zero] at pos;omega
 let hd:=ext (planeMap high)
 let lo:=ext (planeMap low)
 refine ⟨hd,?_⟩
 intro hn
 change j₀/e₀+hd^8≠0 at hn
 have yn:y₀≠0:=(_root_.map_ne_zero_iff ext (ext).injective).mpr (A.ulL B)
 have df:rationalDerivative y₀≠0:=by rw[dy];exact pow_ne_zero 128 ee
 have hh:(j₀/e₀+hd^8)^128=lo+a₀^4*(y₀/rationalDerivative y₀):=by
  rw[eq,mul_div_cancel₀ _ (pow_ne_zero _ an),rep,map_add,map_pow,map_add,map_pow]
  change (j₀/e₀+hd^8)^(2^7)=lo+(lo+hd^1024+(j₀/e₀)^128)
  rw[Z5.cancel_pow,←pow_mul,←add_assoc,←add_assoc,CharTwo.add_self_eq_zero,zero_add,add_comm]
  rfl
 have ht:=pow_ne_zero 128 hn
 rw[hh] at ht
 have hx:=ukm ht
 rw[←hh,udA hn,uc8 (pow_ne_zero _ an) (div_ne_zero yn df),
    udA an,ufz yn df,dy,udA ee] at hx
 have ge:0≤spatialDegree e₀:=by
  dsimp only[e₀]
  rw[uec jK _ (uAHC en),spatialDegree_algebraMap]
  exact Int.natCast_nonneg _
 have ga:spatialDegree a₀=0:=by
  dsimp only[a₀]
  rw[uec jK _ (uAHC (C_ne_zero.mpr A.gamma_ne)),spatialDegree_algebraMap,natDegree_C]
  rfl
 have gl:spatialDegree lo<1024:=by
  dsimp only[lo]
  rw[uec jK _ (uAHC ln),spatialDegree_algebraMap]
  norm_num at deg
  exact_mod_cast deg
 change 128*spatialDegree (j₀/e₀+hd^8)≤max 1023 (spatialDegree y₀)
 norm_num at hx
 omega
end
end ProximityPrize.SubmissionBinaryLower.T60
end
section
section ProofsAffineRatio72
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60.Z5
open Polynomial ubQ
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "∂" => rationalDerivative
variable {Y₀ M U f C₀ : FractionRing (Polynomial F)}




lemma uBTJ {l:ℕ} (s:Split Y₀) (mn:M≠0) (dm:∂ M≠0) (sm:l<4)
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

end ProximityPrize.SubmissionBinaryLower.T60.Z5
end ProofsAffineRatio72

section ProofsOctBounds72
set_option maxHeartbeats 1800000
set_option maxRecDepth 4800
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.T60.Oct72
open Polynomial ubQ
open scoped Classical Matrix
variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "∂" => rationalDerivative
variable {M P Q W Y₀ U f : FractionRing F[X]}

/-- Eighth powers constrain the residue of every order, including at poles. -/
theorem uBGM (x:F) (mn:M≠0) (pn:P≠0) (qn:Q≠0) (wn:W≠0)
    (p0:0≤ord x P) (wt:∂ M=W^8) (qt:Q^8=M+W^8*P) :
    ord x M%8≤1 ∧ ord x M/8≤ord x Q ∧ ord x M/8≤ord x W := by
  have dm:∂ M≠0:=by rw[wt];exact pow_ne_zero _ wn
  have o:=ugV x mn dm
  rw[wt,ord_pow x wn] at o
  have qp: M+W^8*P≠0:=qt ▸ pow_ne_zero _ qn
  have lo:=ulG x mn (mul_ne_zero (pow_ne_zero 8 wn) pn) qp
  rw[←qt,ord_pow x qn,ord_mul x (pow_ne_zero 8 wn) pn,ord_pow x wn] at lo
  norm_num at o lo
  have upper: min (8*ord x Q) (8*ord x W+ord x P) ≤ ord x M := by
    have rev:Q^8+W^8*P=M:=by rw[qt,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    have pm:=ulG x (pow_ne_zero 8 qn) (mul_ne_zero (pow_ne_zero 8 wn) pn)
      (show Q^8+W^8*P≠0 by rwa[rev])
    rw[ord_pow x qn,ord_mul x (pow_ne_zero 8 wn) pn,ord_pow x wn,rev] at pm
    norm_num at pm
    omega
  clear * - o lo upper p0
  omega

theorem uCAY (mn:M≠0) (pn:P≠0) (qn:Q≠0) (wn:W≠0)
    (pd:spatialDegree P<64) (wt:∂ M=W^8) (qt:Q^8=M+W^8*P) :
    8*spatialDegree Q≤spatialDegree M+63 ∧ 8*spatialDegree W≤spatialDegree M := by
  have dm:∂ M≠0:=by rw[wt];exact pow_ne_zero _ wn
  have o:=ujh _ dm
  rw[wt,udA wn] at o
  have qp: M+W^8*P≠0:=by rw[←qt];exact pow_ne_zero _ qn
  have lo:=ukm qp
  rw[←qt,udA qn,uc8 (pow_ne_zero 8 wn) pn,
    udA wn] at lo
  norm_num at o lo
  omega

structure SupplyOct72 (Y₀ f Q W T V:E) : Prop where
  deg : 8*spatialDegree (Q+T^8*W)≤spatialDegree (Y₀*f)+63 ∧ 8*spatialDegree W≤spatialDegree (Y₀*f)
  site : ∀ x:F, let m:=ord x (Y₀*f)
    m%8≤1 ∧ m/8≤ord x (Q+T^8*W) ∧ m/8≤ord x W
  near : ∀ x:F, Z5.Near Y₀ f x → let n:=ord x Y₀+ord x (f+1)
    n%8≤1 ∧ n/8≤ord x Q ∧ n/8≤ord x (W+V^8)

theorem uDhE {T V:E} (s:Z5.Split Y₀) (df:∂ f≠0) (wt:∂ (Y₀*f)=W^8) (dw:∂ W≠0)
    (ut:Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀=U^8) (du:∂ U≠0) (pn:P≠0)
    (pr:∀ x:F,0≤ord x P) (pd:spatialDegree P<64) (pt:Y₀/∂ Y₀=P+(T^8)^8)
    (vt:∂ Y₀=(V^8)^8) :
    SupplyOct72 Y₀ f (U*W) W T V := by
  have wn:=Z5.nz dw
  have w8:=pow_ne_zero 8 wn
  have un:=Z5.nz du
  have mn:=mul_ne_zero s.nz (Z5.nz df)
  have eq:(U*W)^8=Y₀*f+W^8*(Y₀/∂ Y₀):=by
    rw[mul_pow,←ut,wt,add_mul,div_mul_cancel₀ _ w8,mul_comm (Y₀/∂ Y₀)]
  have v8 (a:E):∂ (a^8)=0:=by rw[show (8:ℕ)=4*2 by decide,pow_mul,Z5.uzS]
  have tn:U*W+T^8*W≠0:=by
    rw[←add_mul];exact mul_ne_zero (Z5.nz (by rw[Z5.ds_shift (v8 T)];exact du)) wn
  have eq':(U*W+T^8*W)^8=Y₀*f+W^8*P:=by
    rw[show (8:ℕ)=2^3 from rfl,Z5.cancel_pow]
    change (U*W)^8+(T^8*W)^8=_
    rw[eq,pt,mul_add,mul_pow (T^8),mul_comm ((T^8)^8),add_assoc,add_assoc,
      CharTwo.add_self_eq_zero,add_zero]
    rfl
  refine ⟨uCAY mn pn tn wn pd wt eq',fun x=>uBGM x mn pn tn wn (pr x) wt eq',?_⟩
  intro x near
  obtain ⟨en,_,ny,_,_⟩:=near
  have wv:W+V^8≠0:=Z5.nz (by rw[Z5.ds_shift (v8 V)];exact dw)
  have pn':=div_ne_zero s.nz s.dy
  have p0:0≤ord x (Y₀/∂ Y₀):=by rw[ord_div x s.nz s.dy,ny,sub_zero];exact en
  have fn:f+1≠0:=Z5.nz (by rw[Z5.ds_shift Z5.derivative_one];exact df)
  have wt':∂ (Y₀*(f+1))=(W+V^8)^8:=by
    rw[mul_add,mul_one,ufR,wt,vt]
    exact (Z5.cancel_pow W (V^8) 3).symm
  have qn':(U*W)^8=Y₀*(f+1)+(W+V^8)^8*(Y₀/∂ Y₀):=by
    have et:(W+V^8)^8=W^8+∂ Y₀:=by rw[vt];exact Z5.cancel_pow W (V^8) 3
    rw[et,add_mul,mul_div_cancel₀ _ s.dy,mul_add Y₀ f,mul_one,eq]
    rw[add_assoc (Y₀*f),add_comm _ Y₀,←add_assoc Y₀,CharTwo.add_self_eq_zero,zero_add]
  have h:=uBGM x (mul_ne_zero s.nz fn) pn' (mul_ne_zero un wn) wv p0 wt' qn'
  rw[ord_mul x s.nz fn] at h
  exact h
end ProximityPrize.SubmissionBinaryLower.T60.Oct72
end
end ProofsOctBounds72
end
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
private theorem uBhk {g l y k w z a v u:E} (wn:w≠0) (yn:y≠0) (vn:v≠0)
 (fac:g*l=w^2*y) (e:E) :
 (e^(2^3)*(a^2*g)*z^2*(k^2*u)/(v^2*(1:E)))*y=
  (e^4*a*g*z*k/(v*w))^2*(l*u):=by
 rw[mul_one,div_mul_eq_mul_div]
 have al:g*y=g^2*l/w^2:=by
  rw[eq_div_iff (pow_ne_zero 2 wn)]
  linear_combination -g*fac
 rw[show e^(2^3)*(a^2*g)*z^2*(k^2*u)*y=e^8*a^2*z^2*k^2*u*(g*y) by norm_num;ring,al]
 field_simp
 <;>ring

theorem uBhi (data:A.TerminalData B r) (e:K[X]) (dPow:B.den=e^(2^3)) :
 ∃ C₀:EL,ext (rhoErrorA data)*ext (A.terminalY B)*ext (planeMap A.Y)=
   C₀^2*(ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction):=by
 have fac:planeMap (D.gj 2)*(planeMap (D.gj 1)/planeMap Ndom)=A.layer.next^2*planeMap A.Y:=by
  rw[←mul_div_assoc,←map_mul]
  exact A.layer.factor
 have y:planeMap A.Y≠0:=plane_ne (uic A.layer.coprime).ne_zero
 have a:=uBhk (k:=A.terminalK) (u:=data.direction) (a:=planeMap (C A.gamma))
   (z:=A.terminalZ B) A.layer.next_ne y data.terminalV_ne fac (planeMap e)
 have h:rhoErrorA data*A.terminalY B*planeMap A.Y=
   (planeMap e^4*planeMap (C A.gamma)*planeMap (D.gj 2)*A.terminalZ B*A.terminalK/(A.terminalV B*A.layer.next))^2*
   (planeMap (D.gj 1)/planeMap Ndom*data.direction):=by
  rw[←a,rhoErrorA,NativeAlphaData.TerminalData.S,data.det,dPow,map_pow,mul_one,
     ←div_div,div_mul_cancel₀ _ (A.ulL B)]
 refine ⟨ext (planeMap e^4*planeMap (C A.gamma)*planeMap (D.gj 2)*A.terminalZ B*A.terminalK/(A.terminalV B*A.layer.next)),?_⟩
 simpa only [map_mul,map_pow] using congrArg ext h

private theorem uCT1 {b c:EL} (n:c^2*b≠0) :
 ∂ (c^2*b)/(c^2*b)=∂ b/b:=by
 have cn:=left_ne_zero_of_mul n
 rw[ugO,Z5.uzS,zero_mul,zero_add,mul_div_mul_left _ _ cn]

theorem uBhf (data:A.TerminalData B r) (e:K[X]) (dPow:B.den=e^(2^3)) :
 ∂ (ext (rhoErrorA data)*ext (A.terminalY B)*ext (planeMap A.Y))/
   (ext (rhoErrorA data)*ext (A.terminalY B)*ext (planeMap A.Y))=
 ∂ (ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction)/
   (ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction):=by
 obtain ⟨c,h⟩:=uBhi data e dPow
 rw[h]
 apply uCT1
 rw[←h]
 exact mul_ne_zero (mul_ne_zero (u39 data) (extend_ne (A.ulL B)))
   (extN5 (uic A.layer.coprime).ne_zero)

theorem uAsJ (data:A.TerminalData B r) (e:K[X]) (dPow:B.den=e^(2^3)) :
 ∂ (ext (rhoErrorA data))/ext (rhoErrorA data)+(ext (A.terminalCross B))^4/
   ((ext (planeMap (C A.gamma)))^4*ext (A.terminalY B)*ext (planeMap A.Y))=
 ∂ (ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction)/
   (ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction):=
 (uAsI data).symm.trans (uBhf data e dPow)
end
end ProximityPrize.SubmissionBinaryLower.T60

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

private theorem uBhQ (x:L) {a b f d:EL} (an:a≠0) (bn:b≠0) (fn:f≠0)
 (eq:f+1=a+b) (dn:d≠0) (sn:∂ a/a+d≠0) (fp:0<ord x f) (bp:0<ord x b) :
 min (min (ord x f-1) (ord x b-1)) (ord x d)≤ord x (∂ a/a+d):=by
 by_cases z:∂ a=0
 ·rw[z,zero_div,zero_add];exact min_le_right _ _
 have e:f+b=a+1:=by
   rw[←add_zero (f+b),←Z5.add_zero 1,←add_assoc,add_right_comm f b 1,eq,add_assoc a,Z5.add_zero,add_zero]
 have dh:∂ (a+1)=∂ a:=by
  rw[ufR,←map_one (algebraMap L[X] EL),ufU,derivative_one,map_zero,add_zero]
 have pn:a+1≠0:=Z5.nz (by rw[dh];exact z)
 have lo:=ulG x fn bn (show f+b≠0 by rw[e];exact pn)
 rw[e] at lo
 have hi:0<ord x (a+1):=lt_of_lt_of_le (lt_min fp bp) lo
 have hu:=(uiJ x (one_ne_zero:(1:EL)≠0) pn (by simpa only [ord_one] using hi)).2
 rw[add_comm 1,add_assoc,Z5.add_zero,add_zero,ord_one] at hu
 have hd:=ugV x pn (by rw[dh];exact z)
 rw[dh] at hd
 have hl:=ulG x (div_ne_zero z an) dn sn
 rw[ord_div x z an,hu] at hl
 clear * - hl hd lo;omega

theorem uAAO (data:A.TerminalData B r) (x:L) (m:ℤ) :
 ord x (ext data.direction)=(data.pointNumbers x m).firstDirection-(data.pointNumbers x m).secondNumerator:=by
 change _=ord x (ext R)-ord x (ext (planeMap (A.secondG B)))
 have z:=congrArg (ord x) (congrArg ext data.R_eq)
 rw[map_mul,ord_mul x (extN5 data.secondG_ne) (extend_ne data.direction_ne)] at z
 exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans z.symm))

theorem u38 (data:A.TerminalData B r) (input:NativeInputs A r) (x:L) (m:ℤ) :
 ord x (ext (planeMap (D.gj 1)/planeMap Ndom))=(data.pointNumbers x m).middle:=by
 have mn:Ndom≠0:=by intro hz;have a:=ucP.udu;rw[hz,natDegree_zero] at a;omega
 rw[map_div₀,ord_div x (extN5 input.bn) (extN5 mn)]
 rfl

theorem uAsG (data:A.TerminalData B r) (input:NativeInputs A r) (x:L) (e:K[X])
 (dPow:B.den=e^(2^3)) {f:EL} (hf:rho data=f^((2:ℕ)^0))
 {kind:TerminalSiteKind} {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m))
 (dn:∂ (ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction)≠0) :
 let n:=data.pointNumbers x m
 let i:=kind.lowAllowance
 let g:=n.secondNumerator
 let r:=2*n.terminalDenominator+n.finalSource
 let w:=g-n.firstDirection
 let l:=ext (planeMap (D.gj 1)/planeMap Ndom)
 let h:=ord x (∂ (l*ext data.direction)/(l*ext data.direction))+ord x l
 ∀ b:ℤ,b≤n.middle →
   b-(b-w)%2≤h ∧
   (0<ord x f → r+i<2*g →
    min (min (b+ord x f-1) (b+g-(r+i)/2-1)) (2*r-n.finalSource-n.leading)≤h):=by
 intro n i g t w l h b low
 have lm:ord x l=n.middle:=u38 data input x m
 have ud:ord x (ext data.direction)= -w:=by rw[uAAO data x m];dsimp only[w,g,n];omega
 have nz:=Z5.nz dn
 constructor
 ·have lo:=ugV x nz dn
  have h1:ord x (l*ext data.direction)=n.middle-w:=by
    rw[ord_mul x (left_ne_zero_of_mul nz) (extend_ne data.direction_ne),lm,ud];omega
  change ord x (l*ext data.direction)-ord x (l*ext data.direction)%2≤_ at lo
  dsimp only[h]
  rw[ord_div x dn nz,lm,h1]
  rw[h1] at lo
  clear * - lo low;omega
 intro fp gap
 let a:=ext (rhoErrorA data)
 let c:=ext (rhoErrorB A B)
 let d:=(ext (A.terminalCross B))^4/((ext (planeMap (C A.gamma)))^4*ext (A.terminalY B)*ext (planeMap A.Y))
 have bn:c≠0:=extend_ne (div_ne_zero (mul_ne_zero (plane_ne data.secondG_ne) (plane_ne A.layer.den_ne)) data.terminalCross_ne)
 have ng:=extN5 (C_ne_zero.mpr A.gamma_ne)
 have ny:ext (planeMap A.Y)≠0:=extN5 (uic A.layer.coprime).ne_zero
 have nt:=extend_ne (A.ulL B)
 have nc:=extend_ne data.terminalCross_ne
 have nd:d≠0:=div_ne_zero (pow_ne_zero _ nc) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ng) nt) ny)
 have hm:=pr.middle_lower
 have ff:=pr.first_factor
 have ss:=pr.second_factor
 have er:=pr.D_eq
 have ii:=pr.first_source_simple
 have fr:=pr.first_denominator_nonneg
 have co:ord x c=g+n.firstDenominator-n.crossPolynomial:=(u2r data x).2
 have bl:g-(t+i)/2≤ord x c:=by
   rw[co]
   dsimp only[t,n,i]
   have nn:=pr.leading_nonneg
   have ni:0≤kind.lowAllowance:=by cases kind <;> decide
   clear * - hm ff ss er ii fr nn ni;omega
 have bp:0<ord x c:=by clear * - bl gap;omega
 have dc:ord x d=4*n.crossPolynomial-n.finalSource-n.initialSource:=by
  have zg:ord x (ext (planeMap (C A.gamma)))=0:=by
   rw[ucj]
   simp [A.gamma_ne]
  dsimp only[d]
  rw[ord_div x (pow_ne_zero _ nc) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ng) nt) ny),ord_pow x nc,
     ord_mul x (mul_ne_zero (pow_ne_zero _ ng) nt) ny,ord_mul x (pow_ne_zero _ ng) nt,ord_pow x ng,zg]
  change (↑(4:ℕ):ℤ)*n.crossPolynomial-((↑(4:ℕ):ℤ)*0+n.finalSource+n.initialSource)=_
  norm_num;ring
 have line:ord x d+n.middle=2*t-n.finalSource-n.leading:=by
  rw[dc]
  dsimp only[t,n]
  clear * - ff ss er;omega
 have he:∂ a/a+d=∂ (l*ext data.direction)/(l*ext data.direction):=uAsJ data e dPow
 have e1:f+1=a+c:=by
  have hh:rho data=f:=by simpa using hf
  rw[←hh];exact uwA data
 have fn:f≠0:=by
  have hh:rho data=f:=by simpa using hf
  rw[←hh];exact rho_ne data
 have cost:=uBhQ x (u39 data) bn fn e1 nd (by rw[he];exact div_ne_zero dn nz) fp bp
 rw[he] at cost
 dsimp only[h];rw[lm]
 clear * - cost line low bl;omega
theorem contactFeeE874 (data:A.TerminalData B r) (input:NativeInputs A r) (x:L) (e:K[X])
 (dPow:B.den=e^(2^3)) {f:EL} (hf:rho data=f^((2:ℕ)^2))
 {kind:TerminalSiteKind} {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m))
 (gd:8∣(data.pointNumbers x m).secondNumerator) (zd:8∣(data.pointNumbers x m).secondDenominator) :
 let n:=data.pointNumbers x m
 let g:=n.secondNumerator
 let t:=2*n.terminalDenominator+n.finalSource
 let w:=g-n.firstDirection
 let l:=ext (planeMap (D.gj 1)/planeMap Ndom)
 let v:=l*ext data.direction
 let Cx:=(t-n.firstCoefficient)/2
 let F:=n.middle+w+n.firstCoefficient-n.leading-g+(Cx-Cx%2)
 let h:=ord x (∂ v/v)+ord x l
 (∂ v=0 → F≤2*t-n.finalSource-n.leading ∧ (n.middle-w)%2=0) ∧
 (∂ v≠0 → min F (2*t-n.finalSource-n.leading)≤h ∧ n.middle-(n.middle-w)%2≤h):=by
 intro n g t w l v Cx F h
 have lm:ord x l=n.middle:=u38 data input x m
 have ud:ord x (ext data.direction)= -w:=by rw[uAAO data x m];dsimp only[w,g,n];omega
 have mn:Ndom≠0:=by intro hz;have hh:=ucP.udu;rw[hz,natDegree_zero] at hh;omega
 have ln:l≠0:=extend_ne (div_ne_zero (plane_ne input.bn) (plane_ne mn))
 have vn:v≠0:=mul_ne_zero ln (extend_ne data.direction_ne)
 have vo:ord x v=n.middle-w:=by rw[show v=l*ext data.direction from rfl,ord_mul x ln (extend_ne data.direction_ne),lm,ud];omega
 let a:=ext (rhoErrorA data)
 let c:=ext (rhoErrorB A B)
 let d:=(ext (A.terminalCross B))^4/((ext (planeMap (C A.gamma)))^4*ext (A.terminalY B)*ext (planeMap A.Y))
 have bn:c≠0:=extend_ne (div_ne_zero (mul_ne_zero (plane_ne data.secondG_ne) (plane_ne A.layer.den_ne)) data.terminalCross_ne)
 have ng:=extN5 (C_ne_zero.mpr A.gamma_ne)
 have ny:ext (planeMap A.Y)≠0:=extN5 (uic A.layer.coprime).ne_zero
 have nt:=extend_ne (A.ulL B)
 have nc:=extend_ne data.terminalCross_ne
 have nd:d≠0:=div_ne_zero (pow_ne_zero _ nc) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ng) nt) ny)
 have hm:=pr.middle_lower
 have ff:=pr.first_factor
 have ss:=pr.second_factor
 have er:=pr.D_eq
 have ii:=pr.first_source_simple
 have fr:=pr.first_denominator_nonneg
 have co:ord x c=g+n.firstDenominator-n.crossPolynomial:=(u2r data x).2
 have dc:ord x d=4*n.crossPolynomial-n.finalSource-n.initialSource:=by
  have zg:ord x (ext (planeMap (C A.gamma)))=0:=by
   rw[ucj]
   simp [A.gamma_ne]
  dsimp only[d]
  rw[ord_div x (pow_ne_zero _ nc) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ng) nt) ny),ord_pow x nc,
     ord_mul x (mul_ne_zero (pow_ne_zero _ ng) nt) ny,ord_mul x (pow_ne_zero _ ng) nt,ord_pow x ng,zg]
  change (↑(4:ℕ):ℤ)*n.crossPolynomial-((↑(4:ℕ):ℤ)*0+n.finalSource+n.initialSource)=_
  norm_num;ring
 have line:ord x d+n.middle=2*t-n.finalSource-n.leading:=by
  rw[dc]
  dsimp only[t,n]
  clear * - ff ss er;omega
 have he:∂ a/a+d=∂ (l*ext data.direction)/(l*ext data.direction):=uAsJ data e dPow
 have Cx0:t-n.firstCoefficient=2*n.crossPolynomial:=by
  dsimp only[t,n];clear * - ss er;omega
 have an:a≠0:=u39 data
 have lo (da:∂ a≠0):F≤ord x (∂ a/a)+n.middle:=by
  have de:∂ c=∂ a:=by
   have e1:f^((2:ℕ)^2)+1=a+c:=hf ▸ uwA data
   have one:∂ (1:EL)=0:=by rw[←map_one (algebraMap L[X] EL),ufU,derivative_one,map_zero]
   have hd:=congrArg rationalDerivative e1
   rw[ufR,ufR,one,add_zero,show (2:ℕ)^2=2*2 by decide,pow_mul,Z5.uzS] at hd
   exact (eq_neg_of_add_eq_zero_right hd.symm).trans (CharTwo.neg_eq _)
  have bc:g+n.secondDenominator-n.crossPolynomial-n.crossPolynomial%2≤ord x (∂ a):=by
   by_cases gz:g=0
   ·have dc1:∂ (c+1)=∂ a:=by
     rw[ufR,←map_one (algebraMap L[X] EL),ufU,derivative_one,map_zero,add_zero,de]
    have pn:c+1≠0:=Z5.nz (by rw[dc1];exact da)
    have pc:c+1=ext (planeMap A.G)*ext (planeMap B.den)/ext (A.terminalCross B):=by
     dsimp only[c,rhoErrorB]
     rw[map_div₀,map_mul,div_add_one nc,← map_mul,←map_add]
     congr 2
     rw[data.cross_eq,add_comm (planeMap A.G*planeMap B.den),←add_assoc,Z5.add_zero,zero_add,map_mul]
    have pd:ord x (c+1)=n.firstNumerator+n.secondDenominator-n.crossPolynomial:=by
     have pp:=pn
     rw[pc] at pp ⊢
     have nn:=left_ne_zero_of_mul (div_ne_zero_iff.mp pp).1
     rw[ord_div x (div_ne_zero_iff.mp pp).1 nc,ord_mul x nn (extN5 B.den_ne)]
     rfl
    have h0:=ugV x pn (by rw[dc1];exact da)
    rw[dc1,pd] at h0
    have first:0≤n.firstNumerator:=pr.first_numerator_nonneg
    change 8∣n.secondDenominator at zd
    clear * - gz h0 first zd;omega
   have lower:=ugV x bn (by rw[de];exact da)
   rw[de,co] at lower
   have zero:g=0∨n.secondDenominator=0:=pr.coprime_second
   change 8∣g at gd
   change 0≤n.firstDenominator at fr
   clear * - lower zero gz gd fr;omega
  have oa:ord x a=n.secondDenominator+n.leading+2*(g-3*n.terminalDenominator)+n.resultantDirection-2*n.terminalVOrder-n.finalSource:=(u2r data x).1
  have vv:n.terminalVOrder=n.determinantRoot-2*n.terminalDenominator:=pr.V_eq
  have ss0:n.resultantDirection=n.determinant+n.firstDirection-n.secondNumerator:=pr.S_eq
  have det:n.determinant=2*n.determinantRoot:=pr.det_eq
  rw[ord_div x da an]
  dsimp only[F,Cx,w,t,g] at *
  clear * - bc oa vv ss0 det Cx0;omega
 change ∂ a/a+d=∂ v/v at he
 constructor
 ·intro dz
  have eq:∂ a/a=d:=by rw[dz,zero_div] at he;exact (eq_neg_of_add_eq_zero_left he).trans (CharTwo.neg_eq _)
  have da:∂ a≠0:=by intro z;rw[z,zero_div] at eq;exact nd eq.symm
  have low:=lo da
  rw[eq,line] at low
  refine ⟨low,?_⟩
  obtain ⟨y,hy⟩:=(uh9 v).mp dz
  have yn:y≠0:=by intro e;apply vn;rw[hy,e];simp
  rw[hy,ord_pow x yn,Nat.cast_ofNat] at vo
  clear * - vo;omega
 intro dv
 constructor
 ·unfold h
  rw[lm,←he]
  by_cases da:∂ a=0
  ·rw[da,zero_div,zero_add,line];exact min_le_right _ _
  have low:=lo da
  have mm:=ulG x (div_ne_zero da an) nd (by rw[he];exact div_ne_zero dv vn)
  clear * - low mm line;omega
 have lower:=ugV x vn dv
 rw[vo] at lower
 unfold h
 rw[ord_div x dv vn,lm,vo]
 clear * - lower;omega

end
end ProximityPrize.SubmissionBinaryLower.T60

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
noncomputable def ux6 (A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q) : EL :=
 ext (planeMap A.layer.den/A.terminalCross B)


private theorem uCD2 (data:A.TerminalData B r) (x:L)
 {kind:TerminalSiteKind} {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m)) :
 let n:=data.pointNumbers x m
 0<n.crossPolynomial → n.crossPolynomial<n.secondNumerator → n.firstDenominator=0:=by
  intro n xp xl
  have ha:0<n.firstNumerator:=by
   have hu:=pr.cross_upper_first
   have hz:=pr.coprime_second
   have hd:=pr.first_denominator_nonneg
   dsimp only[n] at *
   clear * - hu hz hd xp xl
   omega
  let jK:=algebraMap K L
  have cp:IsCoprime A.G A.layer.den:=by
   obtain ⟨u,v,h⟩:=A.layer.coprime
   let iv:=C A.gamma⁻¹
   have unit:iv*C A.gamma=1:=by rw[show iv=C A.gamma⁻¹ from rfl,←C_mul,inv_mul_cancel₀ A.gamma_ne,map_one]
   refine ⟨u*iv,v-u*iv*A.nu,?_⟩
   unfold NativeAlphaData.G alphaG
   calc
    _=u*(iv*C A.gamma)*A.layer.num+v*A.layer.den:=by ring
    _=_:=by rw[unit,mul_one,h]
  change 0<ord x (ext (planeMap A.G)) at ha
  change ord x (ext (planeMap A.layer.den))=0
  rw[ucj] at ha ⊢
  have gm:(A.G.map jK).eval x=0:=by
   by_contra nx
   rw[rootMultiplicity_eq_zero nx,Nat.cast_zero] at ha
   exact lt_irrefl _ ha
  have dm:(A.layer.den.map jK).eval x≠0:=by
   intro en
   obtain ⟨u,v,h⟩:=cp.map (Polynomial.mapRingHom jK)
   have H:=congrArg (eval x) h
   change (u*A.G.map jK+v*A.layer.den.map jK).eval x=(1:L[X]).eval x at H
   simp only[eval_add,eval_mul,eval_one,gm,en,mul_zero,add_zero] at H
   exact zero_ne_one H
  rw[rootMultiplicity_eq_zero dm,Nat.cast_zero]

private theorem uCD8 (x:L) {b a h:EL} (bn:b≠0) (an:a≠0) (hn:h≠0) (hs:h=a+b) :
  ((ord x h=ord x a ∧ ord x h≤ord x b) ∨ (ord x b=ord x h ∧ ord x h≤ord x a) ∨
    (ord x b=ord x a ∧ ord x a≤ord x h)):=by
 subst h
 rcases lt_trichotomy (ord x a) (ord x b) with l|eq|r
 · left;rw[(uiJ x an bn l).2];exact ⟨rfl,l.le⟩
 · right;right;exact ⟨eq.symm,by simpa only [eq,min_self] using ulG x an bn hn⟩
 · right;left;rw[add_comm,(uiJ x bn an r).2];exact ⟨rfl,r.le⟩

def u55 (i r e w g a z u D χ xx y₀ : ℤ) : Prop :=
 0≤xx ∧ 2*xx≤r+i ∧ 0≤y₀ ∧ y₀≤1 ∧
  χ%2=0 ∧ -xx-1≤χ ∧ (0<xx → xx<g → xx%2=1 → χ= -xx-1) ∧
  let ds:=z+a+2*g-w-r+4*xx-e-y₀
  ((D+u=ds ∧ D+u≤χ+g) ∨ (χ+g=D+u ∧ D+u≤ds) ∨ (χ+g=ds ∧ ds≤D+u))

theorem uAFB (data:A.TerminalData B r) (x:L) (J e:K[X])
 (gPow:A.secondG B=J^(2^3)) (dPow:B.den=e^(2^3))
 {f:EL} (df:∂ f≠0) (hf:rho data=f^((2:ℕ)^0))
 {kind:TerminalSiteKind} {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m))
 (dz:∂ (ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction)=0) :
 let n:=data.pointNumbers x m
 let i:=kind.lowAllowance
 let g:=n.secondNumerator
 let z:=n.secondDenominator
 let a:=n.leading
 let t:=2*n.terminalDenominator+n.finalSource
 let w:=g-n.firstDirection
 let u:=ord x f
 let l:=ord x (∂ f/f)
 (∂ (ux6 A B)=0 → z+a+2*g-w-t-n.finalSource-1≤l+u) ∧
 (∂ (ux6 A B)≠0 → u55 i t n.finalSource w g a z u l (ord x (∂ (ux6 A B))) n.crossPolynomial n.initialSource):=by

 intro n i g z a t w u l
 let h:=ext (rhoErrorA data)
 let b:=ux6 A B
 let G:=ext (planeMap (A.secondG B))
 let d:=(ext (A.terminalCross B))^4/((ext (planeMap (C A.gamma)))^4*ext (A.terminalY B)*ext (planeMap A.Y))
 have ng:=extN5 (C_ne_zero.mpr A.gamma_ne)
 have ny:ext (planeMap A.Y)≠0:=extN5 (uic A.layer.coprime).ne_zero
 have nt:=extend_ne (A.ulL B)
 have nc:=extend_ne data.terminalCross_ne
 have nd:d≠0:=div_ne_zero (pow_ne_zero _ nc) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ng) nt) ny)
 have dc:ord x d=4*n.crossPolynomial-n.finalSource-n.initialSource:=by
  have zg:ord x (ext (planeMap (C A.gamma)))=0:=by
   rw[ucj]
   simp [A.gamma_ne]
  dsimp only[d]
  rw[ord_div x (pow_ne_zero _ nc) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ng) nt) ny),ord_pow x nc,
     ord_mul x (mul_ne_zero (pow_ne_zero _ ng) nt) ny,ord_mul x (pow_ne_zero _ ng) nt,ord_pow x ng,zg]
  change (↑(4:ℕ):ℤ)*n.crossPolynomial-((↑(4:ℕ):ℤ)*0+n.finalSource+n.initialSource)=_
  norm_num;ring
 have hn:h≠0:=u39 data
 have log:∂ h/h=d:=by
   have eq:∂ h/h+d=0:=by rw[show ∂ h/h+d=_ from uAsJ data e dPow,dz,zero_div]
   exact (eq_neg_of_add_eq_zero_left eq).trans (CharTwo.neg_eq _)
 have dh:∂ h≠0:=by intro h0;rw[h0,zero_div] at log;exact nd log.symm
 have ds:ord x (∂ h)=z+a+2*g-w-t+4*n.crossPolynomial-n.finalSource-n.initialSource:=by
   have oa:ord x h=z+a+2*(g-3*n.terminalDenominator)+n.resultantDirection-2*n.terminalVOrder-n.finalSource:=
     (u2r data x).1
   have oh:=congrArg (ord x) log
   rw[ord_div x dh hn,dc,oa] at oh
   have vv:n.terminalVOrder=n.determinantRoot-2*n.terminalDenominator:=pr.V_eq
   have ss:n.resultantDirection=n.determinant+n.firstDirection-n.secondNumerator:=pr.S_eq
   have det:n.determinant=2*n.determinantRoot:=pr.det_eq
   dsimp only[w,t,g] at *
   clear * - oh vv ss det
   omega
 have og:∂ G=0:=by
   dsimp only[G]
   rw[gPow,show (2:ℕ)^3=4*2 by decide,pow_mul,map_pow,map_pow,Z5.uzS]
 have hh:rho data=f:=by simpa using hf
 have ident:f+1=h+G*b:=by
   rw[←hh,uwA]
   change _=ext (rhoErrorA data)+ext (planeMap (A.secondG B))*ext (planeMap A.layer.den/A.terminalCross B)
   rw[←map_mul,←mul_div_assoc]
   rfl
 have sum:∂ f=∂ h+G*∂ b:=by
   have p:=congrArg rationalDerivative ident
   rw[ufR,←map_one (algebraMap L[X] EL),ufU,derivative_one,
     map_zero,add_zero,ufR,ugO,og,zero_mul,zero_add] at p
   exact p
 have lu:l+u=ord x (∂ f):=by
   dsimp only[l,u];rw[ord_div x df (Z5.nz df),sub_add_cancel]
 have xn:0≤n.crossPolynomial:=pr.cross_polynomial_nonneg
 have ys:n.initialSource=0∨n.initialSource=1:=pr.first_source_simple
 constructor
 · intro bz
   change ∂ b=0 at bz
   rw[bz,mul_zero,add_zero] at sum
   rw[lu,sum,ds]
   clear * - xn ys
   omega
 intro db
 change ∂ b≠0 at db
 have bn:b≠0:=Z5.nz db
 have bo:ord x b=n.firstDenominator-n.crossPolynomial:=by
   dsimp only[b,ux6]
   rw[map_div₀,ord_div x (extN5 A.layer.den_ne) nc];rfl
 have xx:2*n.crossPolynomial≤t+i:=by
   have lo: -i≤n.firstCoefficient:=pr.uiX
   have de:n.terminalDenominator=n.secondCoefficient+n.crossPolynomial:=pr.D_eq
   have se:n.firstCoefficient=2*n.secondCoefficient+n.finalSource:=pr.second_factor
   dsimp only[t];clear * - lo de se;omega
 refine ⟨xn,xx,by clear * - ys;omega,by clear * - ys;omega,?_,?_,?_,?_⟩
 · change ord x (∂ b)%2=0
   have rn:rationalOdd b≠0:=by intro h;apply db;rw[rationalDerivative,h,zero_pow (by decide)]
   rw[rationalDerivative,ord_pow x rn,Nat.cast_ofNat]
   omega
 · have lo:=ugV x bn db
   rw[bo] at lo
   have nn:0≤n.firstDenominator:=pr.first_denominator_nonneg
   change _≤ord x (∂ b)
   clear * - lo nn;omega
 · intro xp xl odd
   have den:n.firstDenominator=0:=uCD2 data x pr xp xl
   rw[den] at bo
   have bo':ord x b%2=1:=by clear * - bo odd;omega
   change ord x (∂ b)=_
   rw[(uq2 x bn bo').2,bo,zero_sub]
 · have gn:G≠0:=extN5 data.secondG_ne
   have tri:=uCD8 x (mul_ne_zero gn db) dh df sum
   have go:ord x G=g:=rfl
   rw[ord_mul x gn db,go,add_comm g,ds,←lu] at tri
   exact tri
end
end ProximityPrize.SubmissionBinaryLower.T60
end
