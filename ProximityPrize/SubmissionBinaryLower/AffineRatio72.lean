import ProximityPrize.SubmissionBinaryLower.TZ5Locator67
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
