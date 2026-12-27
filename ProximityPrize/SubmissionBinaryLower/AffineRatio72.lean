import ProximityPrize.SubmissionBinaryLower.TMiddle69
import ProximityPrize.SubmissionBinaryLower.ShortOct72
set_option linter.all false
set_option Elab.async false
section ProofsAffineRatio72
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60.Z5
open Polynomial B6407NativePlace
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "∂" => rationalDerivative
variable {Y₀ M U f C₀ : FractionRing (Polynomial F)}

private lemma affine_arith72 (m h w b c:ℤ) (h8:8∣h) (lo:m-m%2≤h)
 (odd:m%2=1 → h=m-1)
 (neg:m<h → 8*w=m-h) (pos:h≤m → 0≤8*w)
 (low:w-w%2≤b) (cn:0≤c) (cb:c%4=b%4) :
 m%8≤1 ∧ -4*(m%8)≤24*b+4*(h-m)+8*c := by
 by_cases lt:m<h
 ·specialize neg lt
  have even:m%2=0:=by by_contra he; specialize odd (by omega);omega
  by_cases e:w= -1
  ·have : -2≤b:=by omega
   by_cases x:b= -2 <;> omega
  have : w= -2 ∨ w≤ -3:=by omega
  rcases this with h|h <;> omega
 ·specialize pos (by omega)
  by_cases e:m%2=1
  ·specialize odd e
   omega
  omega

theorem affine_point72 (s:Split Y₀) (mn:M≠0) (dm:∂ M≠0)
 (eq:M/∂ M+Y₀/∂ Y₀=U^8) (du:∂ U≠0) (x:F) (h8:8∣ord x (∂ M))
 (cn:0≤ord x C₀) (cb:ord x C₀%4=ord x (∂ U)%4) :
 ord x M%8≤1 ∧ -4*(ord x M%8) ≤
  24*ord x (∂ U)+4*(ord x (∂ M)-ord x M)+8*ord x C₀ := by
 obtain ⟨P,W,pn,reg,_,wn,dw,e⟩:=shifted s _ (by decide: 3<4) (U:=U) eq du
 have an:=div_ne_zero mn dm
 have sn:M/∂ M+P≠0:=by rw[e];exact pow_ne_zero _ wn
 have tr:=min_le_ord_add x an pn sn
 rw[e,ord_pow x wn,ord_div x mn dm] at tr
 norm_num at tr
 have b:=rational_derivative_lower_order x wn (show ∂ W≠0 by rw[dw];exact du)
 rw[dw] at b
 have r:=reg x
 refine affine_arith72 _ _ (ord x W) _ _ h8 (rational_derivative_lower_order x mn dm)
  (fun o => (rational_derivative_odd_order x mn o).2) ?_ ?_ b cn cb
 ·intro low
  have t:ord x (M/∂ M)<ord x P:=by rw[ord_div x mn dm];omega
  have z:=(ord_add_of_lt x an pn t).2
  rw[e,ord_pow x wn,ord_div x mn dm] at z
  norm_num at z
  exact z
 ·intro low;omega

theorem affine_near72 (s:Split Y₀) (df:∂ f≠0) (dm:∂ (Y₀*f)≠0)
 (eq:Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀=U^8) (du:∂ U≠0) (x:F)
 (near:Near Y₀ f x) (h8:8∣ord x (∂ (Y₀*f)))
 (cn:0≤ord x C₀) (cb:ord x C₀%4=ord x (∂ U)%4) :
 let y:=24*ord x (∂ U)+4*(ord x (∂ (Y₀*f))-ord x (Y₀*f))+8*ord x C₀
 let D:=ord x (∂ f/f)
 let e:=ord x Y₀
 ∀g:ℤ, 32∣g → (D+e≤0 ∨ 8∣D+2*e) ∧ 3*D+2*e-24≤y ∧
   (3*g-4*e≤y ∨ 6*D-3*g+8*e≤y):=by
 dsimp only
 intro g gd
 obtain ⟨ey,eu,uy,fu,nh⟩:=near
 by_cases pos:0<ord x Y₀+ord x (∂ f/f)
 ·obtain ⟨unit,oo⟩:=ratio_exact s df dm x uy fu pos
  rw[eq,ord_pow x (nz du)] at oo
  norm_num at oo
  rw[ord_mul x s.nz (nz df),fu,unit]
  have low:=rational_derivative_lower_order x (nz du) du
  clear * - oo low gd cn
  omega
 have lo:=near_D df x fu
 have bound:=(affine_point72 s (mul_ne_zero s.nz (nz df)) dm eq du x h8 cn cb).2
 rw[ord_mul x s.nz (nz df),fu] at bound ⊢
 clear * - pos ey eu lo bound gd
 omega

theorem affine_congr72 {J B A e:E} (du:∂ U≠0) (eq:U=A^4+B^4*J) (en:e≠0) (x:F) :
 ord x ((∂ J)*e^4)%4=ord x (∂ U)%4 := by
 have dd:∂ U=B^4*∂ J:=by
  rw[eq,rationalDerivative_add,rationalDerivative_mul,show A^4=(A^2)^2 by ring,
    show B^4=(B^2)^2 by ring,square_zero,square_zero,zero_mul,_root_.zero_add,_root_.zero_add]
 rw[dd] at du ⊢
 obtain ⟨bn,jn⟩:=mul_ne_zero_iff.mp du
 have bb:B≠0:=by intro z;apply bn;rw[z];norm_num
 rw[ord_mul x jn (pow_ne_zero 4 en),ord_mul x bn jn,ord_pow x bb,ord_pow x en]
 norm_num
 <;> omega
lemma affine_inf72 {l:ℕ} (s:Split Y₀) (mn:M≠0) (dm:∂ M≠0) (sm:l<4)
 (eq:M/∂ M+Y₀/∂ Y₀=U^(2^l)) (du:∂ U≠0) :
 spatialDegree ((∂ U)^(2^l)/(M/∂ M)) ≤ 0 := by
 obtain ⟨P,W,pn,_,hd,wn,dw,e⟩:=shifted s _ sm eq du
 have an:=div_ne_zero mn dm
 have sn:M/∂ M+P≠0:=by rw[e];exact pow_ne_zero _ wn
 have deg:=spatialDegree_add_le sn
 rw[e,spatialDegree_pow wn,Nat.cast_pow,Nat.cast_ofNat] at deg
 have dw':∂ W≠0:=by rw[dw];exact du
 have b:=rational_derivative_spatial_degree_le W dw'
 rw[dw] at b
 have lo:=ratio_degree mn dm
 rw[spatialDegree_div (pow_ne_zero _ du) an,spatialDegree_pow du,
   Nat.cast_pow,Nat.cast_ofNat]
 clear * - sm hd deg b lo
 interval_cases l <;> norm_num at * <;> omega

end ProximityPrize.SubmissionBinaryLower.T60.Z5
end ProofsAffineRatio72

section ProofsOctBounds72
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4800
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.T60.Oct72
open Polynomial B6407NativePlace
open scoped Classical Matrix
variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "∂" => rationalDerivative
variable {M P Q W Y₀ U f : FractionRing F[X]}

/-- Eighth powers constrain the residue of every order, including at poles. -/
theorem siteOct72 (x:F) (mn:M≠0) (pn:P≠0) (qn:Q≠0) (wn:W≠0)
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

theorem endOct72 (mn:M≠0) (pn:P≠0) (qn:Q≠0) (wn:W≠0)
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

structure SupplyOct72 (Y₀ f Q W T V:E) : Prop where
  deg : 8*spatialDegree (Q+T^8*W)≤spatialDegree (Y₀*f)+63 ∧ 8*spatialDegree W≤spatialDegree (Y₀*f)
  site : ∀ x:F, let m:=ord x (Y₀*f)
    m%8≤1 ∧ m/8≤ord x (Q+T^8*W) ∧ m/8≤ord x W
  near : ∀ x:F, Z5.Near Y₀ f x → let n:=ord x Y₀+ord x (f+1)
    n%8≤1 ∧ n/8≤ord x Q ∧ n/8≤ord x (W+V^8)

theorem supplyOct72 {T V:E} (s:Z5.Split Y₀) (df:∂ f≠0) (wt:∂ (Y₀*f)=W^8) (dw:∂ W≠0)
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
  have v8 (a:E):∂ (a^8)=0:=by rw[show (8:ℕ)=4*2 by decide,pow_mul,Z5.square_zero]
  have tn:U*W+T^8*W≠0:=by
    rw[←add_mul];exact mul_ne_zero (Z5.nz (by rw[Z5.ds_shift (v8 T)];exact du)) wn
  have eq':(U*W+T^8*W)^8=Y₀*f+W^8*P:=by
    rw[show (8:ℕ)=2^3 from rfl,Z5.cancel_pow]
    change (U*W)^8+(T^8*W)^8=_
    rw[eq,pt,mul_add,mul_pow (T^8),mul_comm ((T^8)^8),add_assoc,add_assoc,
      CharTwo.add_self_eq_zero,add_zero]
    rfl
  refine ⟨endOct72 mn pn tn wn pd wt eq',fun x=>siteOct72 x mn pn tn wn (pr x) wt eq',?_⟩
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
  have h:=siteOct72 x (mul_ne_zero s.nz fn) pn' (mul_ne_zero un wn) wv p0 wt' qn'
  rw[ord_mul x s.nz fn] at h
  exact h
end ProximityPrize.SubmissionBinaryLower.T60.Oct72
end
end ProofsOctBounds72
