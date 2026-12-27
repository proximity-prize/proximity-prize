import ProximityPrize.SubmissionBinaryLower.SingleRatio72
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
section
open B6430Wall1R B6430Wall1Hasse2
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
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
local notation "jK" => algebraMap K L
private lemma planeN5oct {a:K[X]} (ha:a≠0) : planeMap a≠0 :=
 (_root_.map_ne_zero_iff planeMap (IsFractionRing.injective K[X] E)).mpr ha
private lemma ratioFlatOct72 {F:Type*} [Field F] [CharP F 2] {u v a b c:F}
 (an:a≠0) (bn:b≠0) (h:u*b^128=a^4*v+c^128) :
 v / b^128=(u+(c/b)^128)/a^4:=by
 have nb:=pow_ne_zero 128 bn
 rw[div_pow,div_eq_div_iff nb (pow_ne_zero 4 an),add_mul,div_mul_cancel₀ _ nb,h,
    add_assoc,CharTwo.add_self_eq_zero,add_zero,mul_comm]

theorem shortSplitFlatOct72 (J e:K[X]) (en:e≠0) (gPow:A.secondG B=J^(2^5)) (dPow:B.den=e^(2^5)) :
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
  apply ratioFlatOct72 (a:=a₀) (b:=e₀) (c:=j₀) an ee
  dsimp only[y₀,NativeAlphaData.terminalY,j₀,a₀,e₀]
  rw[dPow]
  exact h
 constructor
 ·
  obtain ⟨low,high,pos,deg,_,rep⟩:=native_locator_power_split (5+1) (by omega)
  have ln:low≠0:=by intro hz;rw[hz,natDegree_zero] at pos;omega
  obtain ⟨t,ht⟩:=IsAlgClosed.exists_pow_nat_eq ((jK A.gamma)^4) (n:=2^(5+1)) (by positivity)
  let c:=algebraMap L[X] EL (C t)
  have hc:c^(2^(5+1))=a₀^4:=by
   change (algebraMap L[X] EL (C t))^_=(ext (algebraMap K[X] E (C A.gamma)))^4
   rw[extend_algebraMap,Polynomial.map_C,←map_pow,←map_pow,ht,map_pow,map_pow]
  let V:=(ext (planeMap high)+(j₀/e₀)^(2^(6-5)))/c
  refine ⟨ext (planeMap low)/a₀^4,V,div_ne_zero (extN5 ln) (pow_ne_zero 4 an),?_,?_,?_⟩
  ·intro x
   rw[ord_div x (extN5 ln) (pow_ne_zero 4 an),ord_pow x an,extended_constant_order,extended_polynomial_order]
   simp
  ·rw[spatialDegree_div (extN5 ln) (pow_ne_zero 4 an),spatialDegree_pow an,
      spatialDegree_extend jK _ (planeN5oct ln),spatialDegree_extend jK _ (planeN5oct (C_ne_zero.mpr A.gamma_ne))]
   simp only[planeMap,spatialDegree_algebraMap,natDegree_C,Nat.cast_zero,mul_zero,sub_zero]
   norm_num at deg
   exact_mod_cast deg
  ·rw[eq,rep,map_add,map_add,map_pow,map_pow,←pow_mul V,show 8*8=(2:ℕ)^(5+1) from rfl]
   dsimp only[V]
   rw[div_pow _ c,hc,Z5.cancel_pow,←pow_mul (j₀/e₀),show (2:ℕ)^(6-5)*2^(5+1)=128 by decide,
       ←add_div,add_assoc]
 obtain ⟨low,high,pos,deg,_,rep⟩:=native_locator_power_split 10 (by decide)
 have ln:low≠0:=by intro hz;rw[hz,natDegree_zero] at pos;omega
 let hd:=ext (planeMap high)
 let lo:=ext (planeMap low)
 refine ⟨hd,?_⟩
 intro hn
 change j₀/e₀+hd^8≠0 at hn
 have yn:y₀≠0:=(_root_.map_ne_zero_iff ext (ext).injective).mpr (A.terminalY_ne B)
 have df:rationalDerivative y₀≠0:=by rw[dy];exact pow_ne_zero 128 ee
 have hh:(j₀/e₀+hd^8)^128=lo+a₀^4*(y₀/rationalDerivative y₀):=by
  rw[eq,mul_div_cancel₀ _ (pow_ne_zero _ an),rep,map_add,map_pow,map_add,map_pow]
  change (j₀/e₀+hd^8)^(2^7)=lo+(lo+hd^1024+(j₀/e₀)^128)
  rw[Z5.cancel_pow,←pow_mul,←add_assoc,←add_assoc,CharTwo.add_self_eq_zero,zero_add,add_comm]
  rfl
 have ht:=pow_ne_zero 128 hn
 rw[hh] at ht
 have hx:=spatialDegree_add_le ht
 rw[←hh,spatialDegree_pow hn,spatialDegree_mul (pow_ne_zero _ an) (div_ne_zero yn df),
    spatialDegree_pow an,spatialDegree_div yn df,dy,spatialDegree_pow ee] at hx
 have ge:0≤spatialDegree e₀:=by
  dsimp only[e₀]
  rw[spatialDegree_extend jK _ (planeN5oct en),spatialDegree_algebraMap]
  exact Int.natCast_nonneg _
 have ga:spatialDegree a₀=0:=by
  dsimp only[a₀]
  rw[spatialDegree_extend jK _ (planeN5oct (C_ne_zero.mpr A.gamma_ne)),spatialDegree_algebraMap,natDegree_C]
  rfl
 have gl:spatialDegree lo<1024:=by
  dsimp only[lo]
  rw[spatialDegree_extend jK _ (planeN5oct ln),spatialDegree_algebraMap]
  norm_num at deg
  exact_mod_cast deg
 change 128*spatialDegree (j₀/e₀+hd^8)≤max 1023 (spatialDegree y₀)
 norm_num at hx
 omega
end
end ProximityPrize.SubmissionBinaryLower.T60
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4800
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.T60.FlatOct72
open Polynomial B6407NativePlace
open scoped Classical Matrix
variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "∂" => rationalDerivative
variable {M P Q W Y₀ U f : FractionRing F[X]}

/-- Eighth powers constrain the residue of every order, including at poles. -/
theorem siteFlatOct72 (x:F) (mn:M≠0) (pn:P≠0) (qn:Q≠0) (wn:W≠0)
    (p0:0≤ord x P) (wt:∂ M=W^8) (qt:Q^8=M+W^8*P) :
    ord x M%8≤1 ∧ ord x M/8≤ord x Q ∧ ord x M/8≤ord x W := by
  have dm:∂ M≠0:=by rw[wt];exact pow_ne_zero _ wn
  have o:=rational_derivative_lower_order x mn dm
  rw[wt,ord_pow x wn] at o
  have qp: M+W^8*P≠0:=qt ▸ pow_ne_zero _ qn
  have lo:=min_le_ord_add x mn (mul_ne_zero (pow_ne_zero 8 wn) pn) qp
  rw[←qt,ord_pow x qn,ord_mul x (pow_ne_zero 8 wn) pn,ord_pow x wn] at lo
  norm_num at o lo
  have upper: min (8*ord x Q) (8*ord x W+ord x P) ≤ ord x M := by
    have rev:Q^8+W^8*P=M:=by rw[qt,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    have pm:=min_le_ord_add x (pow_ne_zero 8 qn) (mul_ne_zero (pow_ne_zero 8 wn) pn)
      (show Q^8+W^8*P≠0 by rwa[rev])
    rw[ord_pow x qn,ord_mul x (pow_ne_zero 8 wn) pn,ord_pow x wn,rev] at pm
    norm_num at pm
    omega
  clear * - o lo upper p0
  omega

theorem endFlatOct72 (mn:M≠0) (pn:P≠0) (qn:Q≠0) (wn:W≠0)
    (pd:spatialDegree P<64) (wt:∂ M=W^8) (qt:Q^8=M+W^8*P) :
    8*spatialDegree Q≤spatialDegree M+63 ∧ 8*spatialDegree W≤spatialDegree M := by
  have dm:∂ M≠0:=by rw[wt];exact pow_ne_zero _ wn
  have o:=rational_derivative_spatial_degree_le _ dm
  rw[wt,spatialDegree_pow wn] at o
  have qp: M+W^8*P≠0:=by rw[←qt];exact pow_ne_zero _ qn
  have lo:=spatialDegree_add_le qp
  rw[←qt,spatialDegree_pow qn,spatialDegree_mul (pow_ne_zero 8 wn) pn,
    spatialDegree_pow wn] at lo
  norm_num at o lo
  omega

structure SupplyFlatOct72 (Y₀ f Q W T V:E) : Prop where
  deg : 8*spatialDegree (Q+T^8*W)≤spatialDegree (Y₀*f)+63 ∧ 8*spatialDegree W≤spatialDegree (Y₀*f)
  site : ∀ x:F, let m:=ord x (Y₀*f)
    m%8≤1 ∧ m/8≤ord x (Q+T^8*W) ∧ m/8≤ord x W
  near : ∀ x:F, Z5.Near Y₀ f x → let n:=ord x Y₀+ord x (f+1)
    n%8≤1 ∧ n/8≤ord x Q ∧ n/8≤ord x (W+V^8)

theorem supplyFlatOct72 {T V:E} (s:Z5.Split Y₀) (df:∂ f≠0) (wt:∂ (Y₀*f)=W^8) (dw:∂ W≠0)
    (ut:Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀=U^8) (du:∂ U≠0) (pn:P≠0)
    (pr:∀ x:F,0≤ord x P) (pd:spatialDegree P<64) (pt:Y₀/∂ Y₀=P+(T^8)^8)
    (vt:∂ Y₀=(V^8)^8) :
    SupplyFlatOct72 Y₀ f (U*W) W T V := by
  have wn:=Z5.nz dw
  have w8:=pow_ne_zero 8 wn
  have un:=Z5.nz du
  have mn:=mul_ne_zero s.nz (Z5.nz df)
  have eq:(U*W)^8=Y₀*f+W^8*(Y₀/∂ Y₀):=by
    rw[mul_pow,←ut,wt,add_mul,div_mul_cancel₀ _ w8,mul_comm (Y₀/∂ Y₀)]
  have v8 (a:E):∂ (a^8)=0:=by rw[show (8:ℕ)=4*2 by decide,pow_mul,Z5.square_zero]
  have tn:U*W+T^8*W≠0:=by
    rw[←add_mul];exact mul_ne_zero (Z5.nz (by rw[Z5.ds_shift (v8 T)];exact du)) wn
  have eq':(U*W+T^8*W)^8=Y₀*f+W^8*P:=by
    rw[show (8:ℕ)=2^3 from rfl,Z5.cancel_pow]
    change (U*W)^8+(T^8*W)^8=_
    rw[eq,pt,mul_add,mul_pow (T^8),mul_comm ((T^8)^8),add_assoc,add_assoc,
      CharTwo.add_self_eq_zero,add_zero]
    rfl
  refine ⟨endFlatOct72 mn pn tn wn pd wt eq',fun x=>siteFlatOct72 x mn pn tn wn (pr x) wt eq',?_⟩
  intro x near
  obtain ⟨en,_,ny,_,_⟩:=near
  have wv:W+V^8≠0:=Z5.nz (by rw[Z5.ds_shift (v8 V)];exact dw)
  have pn':=div_ne_zero s.nz s.dy
  have p0:0≤ord x (Y₀/∂ Y₀):=by rw[ord_div x s.nz s.dy,ny,sub_zero];exact en
  have fn:f+1≠0:=Z5.nz (by rw[Z5.ds_shift Z5.derivative_one];exact df)
  have wt':∂ (Y₀*(f+1))=(W+V^8)^8:=by
    rw[mul_add,mul_one,rationalDerivative_add,wt,vt]
    exact (Z5.cancel_pow W (V^8) 3).symm
  have qn':(U*W)^8=Y₀*(f+1)+(W+V^8)^8*(Y₀/∂ Y₀):=by
    have et:(W+V^8)^8=W^8+∂ Y₀:=by rw[vt];exact Z5.cancel_pow W (V^8) 3
    rw[et,add_mul,mul_div_cancel₀ _ s.dy,mul_add Y₀ f,mul_one,eq]
    rw[add_assoc (Y₀*f),add_comm _ Y₀,←add_assoc Y₀,CharTwo.add_self_eq_zero,zero_add]
  have h:=siteFlatOct72 x (mul_ne_zero s.nz fn) pn' (mul_ne_zero un wn) wv p0 wt' qn'
  rw[ord_mul x s.nz fn] at h
  exact h
end ProximityPrize.SubmissionBinaryLower.T60.FlatOct72
end
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.T60
open FlatOct72 Polynomial B6407NativePlace
open scoped Classical
namespace FlatAux
variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "∂" => rationalDerivative
variable {y f G e₀ U W T V : FractionRing F[X]}

/-- Keep both W factors. One handles poles of U after translation by T^8.
The other absorbs the possible one-unit loss on taking a derivative. -/
def charge (y f G e₀ U W:E):E:=
 (∂ G * e₀^2)^2229 * ((∂ U * W^2)^8 / (y*f)^2)^100

theorem atOrd (x:F) (dg:∂ G≠0) (en:e₀≠0) (du:∂ U≠0) (wn:W≠0) (mn:y*f≠0) :
 ord x (charge y f G e₀ U W)=2229*(ord x (∂ G)+2*ord x e₀)
   +100*(8*(ord x (∂ U)+2*ord x W)-2*ord x (y*f)):=by
 have a:=mul_ne_zero dg (pow_ne_zero 2 en)
 have b:=mul_ne_zero du (pow_ne_zero 2 wn)
 have c:=div_ne_zero (pow_ne_zero 8 b) (pow_ne_zero 2 mn)
 rw[charge,ord_mul x (pow_ne_zero 2229 a) (pow_ne_zero 100 c),ord_pow x a,ord_pow x c,
    ord_mul x dg (pow_ne_zero 2 en),ord_pow x en,
    ord_div x (pow_ne_zero 8 b) (pow_ne_zero 2 mn),ord_pow x b,ord_pow x mn,
    ord_mul x du (pow_ne_zero 2 wn),ord_pow x wn]
 simp only [Nat.cast_ofNat]

theorem atTop (sp:Z5.Split y) (df:∂ f≠0) (dg:∂ G≠0) (en:e₀≠0) (du:∂ U≠0) (wn:W≠0)
 (d8:∂ (y*f)=W^8) (eq:y*f/∂ (y*f)+y/∂ y=U^8)
 (gl:128*spatialDegree (∂ G)≤1024+spatialDegree y) :
 128*spatialDegree (charge y f G e₀ U W)≤2229*(1024+spatialDegree y+256*spatialDegree e₀):=by
 have mn:=mul_ne_zero sp.nz (Z5.nz df)
 have dm:∂ (y*f)≠0:=by rw[d8];exact pow_ne_zero 8 wn
 have um:=Z5.ratio_at_infty72 sp mn dm (by decide:3<4) (U:=U) eq du
 rw[spatialDegree_div (pow_ne_zero _ du) (div_ne_zero mn dm),spatialDegree_pow du,
    spatialDegree_div mn dm,d8,spatialDegree_pow wn] at um
 have wm:=rational_derivative_spatial_degree_le _ dm
 rw[d8,spatialDegree_pow wn] at wm
 have a:=mul_ne_zero dg (pow_ne_zero 2 en)
 have b:=mul_ne_zero du (pow_ne_zero 2 wn)
 have c:=div_ne_zero (pow_ne_zero 8 b) (pow_ne_zero 2 mn)
 rw[charge,spatialDegree_mul (pow_ne_zero 2229 a) (pow_ne_zero 100 c),spatialDegree_pow a,spatialDegree_pow c,
    spatialDegree_mul dg (pow_ne_zero 2 en),spatialDegree_pow en,
    spatialDegree_div (pow_ne_zero 8 b) (pow_ne_zero 2 mn),spatialDegree_pow b,spatialDegree_pow mn,
    spatialDegree_mul du (pow_ne_zero 2 wn),spatialDegree_pow wn]
 simp only [Nat.cast_ofNat] at um wm ⊢
 clear * - um wm gl
 omega

theorem atSite (sp:Z5.Split y) (df:∂ f≠0) (dg:∂ G≠0) (en:e₀≠0) (du:∂ U≠0) (wn:W≠0)
 (supply:SupplyFlatOct72 y f (U*W) W T V) (x:F) :
 let j:=ord x G
 let m:=ord x (y*f)
 m%8≤1 ∧ 2229*(j-j%2+2*ord x e₀)-200*(m%8)≤ord x (charge y f G e₀ U W):=by
 have dz:∂ (U+T^8)=∂ U:=by
   apply Z5.ds_shift
   rw[show (8:ℕ)=4*2 by decide,pow_mul,Z5.square_zero]
 have dn:∂ (U+T^8)≠0:=by rw[dz];exact du
 have un:=Z5.nz dn
 obtain ⟨mod8,lo,wt⟩:=supply.site x
 rw[←add_mul,ord_mul x un wn] at lo
 have dg0:=rational_derivative_lower_order x (Z5.nz dg) dg
 have ud:=rational_derivative_lower_order x un dn
 rw[dz] at ud
 refine ⟨mod8,?_⟩
 rw[atOrd x dg en du wn (mul_ne_zero sp.nz (Z5.nz df))]
 clear * - lo wt dg0 ud
 omega

theorem atNear (sp:Z5.Split y) (df:∂ f≠0) (dg:∂ G≠0) (en:e₀≠0) (du:∂ U≠0) (wn:W≠0)
 (d8:∂ (y*f)=W^8) (eq:y*f/∂ (y*f)+y/∂ y=U^8)
 (supply:SupplyFlatOct72 y f (U*W) W T V) (x:F) (nx:Z5.Near y f x) :
 let j:=ord x G
 let n:=ord x y+ord x (f+1)
 n%8≤1 ∧ (ord x (∂ f/f)+ord x y≤0 ∨ 8∣ord x (∂ f/f)+2*ord x y) ∧
 2229*(j-j%2+2*ord x e₀)+800*(n/8-(n/8)%2)-200*ord x y≤ord x (charge y f G e₀ U W):=by
 obtain ⟨rem,uq,_⟩:=supply.near x nx
 have wt:=(supply.site x).2.2
 obtain ⟨ey,_,uy,fu,_⟩:=nx
 rw[ord_mul x (Z5.nz du) wn] at uq
 rw[ord_mul x sp.nz (Z5.nz df),fu,add_zero] at wt
 refine ⟨rem,?_,?_⟩
 ·by_cases pos:0<ord x y+ord x (∂ f/f)
  ·have dm:∂ (y*f)≠0:=by rw[d8];exact pow_ne_zero 8 wn
   have d:=(Z5.ratio_exact sp df dm x uy fu pos).2
   rw[eq,ord_pow x (Z5.nz du)] at d
   simp only [Nat.cast_ofNat] at d
   exact .inr ⟨ord x U,d.symm⟩
  left;omega
 have dg0:=rational_derivative_lower_order x (Z5.nz dg) dg
 have ud:=rational_derivative_lower_order x (Z5.nz du) du
 rw[atOrd x dg en du wn (mul_ne_zero sp.nz (Z5.nz df)),ord_mul x sp.nz (Z5.nz df),fu]
 clear * - dg0 ud ey wt uq
 omega
end FlatAux
open AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1R B6430Wall1Hasse2 BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1600000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
set_option maxHeartbeats 3600000 in
theorem flatAux72 (data:A.TerminalData B r) (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^5)) (dPow:B.den=e^(2^5))
  (df₂:(J*e).derivative≠0)
  (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^0))
  (h3:Z5.Hard72 (ext (A.terminalY B)) f) :
  let y:=ext (A.terminalY B)
  let G:=ext (planeMap J)/ext (planeMap e)
  let e₀:=ext (planeMap e)
  ∃ δ:EL, 128*spatialDegree δ ≤ 2229*(1024+spatialDegree y+256*spatialDegree e₀) ∧
   (∀ x:L, let j:=ord x G
           let m:=ord x (y*f)
           m%8≤1 ∧ 2229*(j-j%2+2*ord x e₀)-200*(m%8)≤ord x δ) ∧
   (∀ x:L, Z5.Near y f x → 0<ord x G →
     let j:=ord x G
     let n:=ord x y+ord x (f+1)
     n%8≤1 ∧ (ord x (rationalDerivative f/f)+ord x y≤0 ∨ 8∣ord x (rationalDerivative f/f)+2*ord x y) ∧
     2229*(j-j%2+2*ord x e₀)+800*(n/8-(n/8)%2)-200*ord x y≤ord x δ)
 :=by
 intro y G e₀
 obtain ⟨W,U,d8,dw,eq,du⟩:=h3
 have sp:=z5split67 J e en gPow dPow
 obtain ⟨⟨P,T₀,pn,pr,pd,pt⟩,L₀,jl⟩:=shortSplitFlatOct72 J e en gPow dPow
 have yn:0≤spatialDegree y:=by
   unfold y
   rw[spatialDegree_extend _ _ (A.terminalY_ne B)]
   unfold NativeAlphaData.terminalY
   rw[spatialDegree_algebraMap]
   exact Int.natCast_nonneg _
 have vt:rationalDerivative y=((ext (planeMap e)^2)^8)^8:=by
   unfold y
   rw[z5dy67,dPow,map_pow,map_pow,←pow_mul,←pow_mul,←pow_mul]
   rfl
 have supply:=supplyFlatOct72 sp df d8 dw eq du pn pr pd pt vt
 have dg:rationalDerivative G≠0:=by
   unfold G
   rw [rationalDerivative_div _ _ (extN5 en),←rationalDerivative_mul,←map_mul,←map_mul]
   apply div_ne_zero _ (pow_ne_zero 2 (extN5 en))
   change rationalDerivative (ext (algebraMap K[X] E (J*e)))≠0
   rw [rationalDerivative_extend,rationalDerivative_algebraMap]
   exact extN5 df₂
 have dz:rationalDerivative (G+L₀^8)=rationalDerivative G:=by
   apply Z5.ds_shift
   rw[show (8:ℕ)=4*2 by decide,pow_mul,Z5.square_zero]
 have dn:rationalDerivative (G+L₀^8)≠0:=by rw[dz];exact dg
 have gl:=jl (Z5.nz dn)
 have hi:=rational_derivative_spatial_degree_le _ dn
 rw[dz] at hi
 have bound:128*spatialDegree (rationalDerivative G)≤1024+spatialDegree y:=by
   change 128*spatialDegree (G+L₀^8)≤max 1023 (spatialDegree y) at gl
   clear * - hi gl yn;omega
 exact ⟨_, FlatAux.atTop sp df dg (extN5 en) du (Z5.nz dw) d8 eq bound,
  FlatAux.atSite sp df dg (extN5 en) du (Z5.nz dw) supply,
  fun x nx _ => FlatAux.atNear sp df dg (extN5 en) du (Z5.nz dw) d8 eq supply x nx⟩
end ProximityPrize.SubmissionBinaryLower.T60
end
