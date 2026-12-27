import ProximityPrize.SubmissionBinaryLower.TZ5Locator67
set_option Elab.async false
set_option linter.all false

section EarlierProof
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60.Z5
open Polynomial B6407NativePlace
open scoped BigOperators Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "∂" => rationalDerivative

variable {Y₀ M U:FractionRing (Polynomial F)} {l:Nat}

lemma ratio_at_infty72 (s:Split Y₀) (mn:M≠0) (dm:∂ M≠0) (sm:l<4)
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

lemma ratio_point72 (s:Split Y₀) (mn:M≠0) (dm:∂ M≠0) (sm:l<3)
 (eq:M/∂ M+Y₀/∂ Y₀=U^(2^l)) (du:∂ U≠0) (x:F) (h8:8∣ord x (∂ M)) :
 -(ord x M%8) ≤ ord x ((∂ U)^(2^l)/(M/∂ M)) := by
 obtain ⟨P,W,pn,reg,_,wn,dw,e⟩:=shifted s _ (by omega: l<4) eq du
 have an:=div_ne_zero mn dm
 have sn:M/∂ M+P≠0:=by rw[e];exact pow_ne_zero _ wn
 have tr:=min_le_ord_add x an pn sn
 rw[e,ord_pow x wn,Nat.cast_pow,Nat.cast_ofNat] at tr
 have dw':∂ W≠0:=by rw[dw];exact du
 have b:=rational_derivative_lower_order x wn dw'
 rw[dw] at b
 have lo:=ratio_order mn dm x
 have r:=reg x
 rw[ord_div x (pow_ne_zero _ du) an,ord_pow x du,
   Nat.cast_pow,Nat.cast_ofNat]
 rw[ord_div x mn dm] at tr lo ⊢
 clear * - sm tr b lo r h8
 interval_cases l <;> norm_num at * <;> omega


variable {f:FractionRing (Polynomial F)}
lemma ratio_near72 (s:Split Y₀) (df:∂ f≠0) (dm:∂ (Y₀*f)≠0) (sm:l<3)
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
 ·obtain ⟨unit,ord⟩:=ratio_exact s df dm x uy fu pos
  rw[eq,ord_pow x (nz du),Nat.cast_pow,Nat.cast_ofNat] at ord
  rw[ord_div x (pow_ne_zero _ du) (div_ne_zero mn dm),
     ord_pow x du,ord_div x mn dm,unit,
     ord_mul x s.nz (nz df),fu,_root_.add_zero,sub_zero,Nat.cast_pow,Nat.cast_ofNat]
  have low:=rational_derivative_lower_order x (nz du) du
  clear * - sm ord low gd
  interval_cases l <;> norm_num at * <;> omega
 have lo:=near_D df x fu
 have bound:=ratio_point72 s mn dm sm eq du x h8
 rw[ord_mul x s.nz (nz df),fu,_root_.add_zero] at bound
 omega


def Light72 (Y₀ f:E) : Prop :=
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
 Light72 Y₀ f ∨ Hard72 Y₀ f := by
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
 refine ⟨_,ratio_at_infty72 s mn dm hs eq du,fun x=>ratio_point72 s mn dm sm eq du x (h8 x),?_⟩
 rintro x ⟨ey,eu,uy,fu,nh⟩
 exact ratio_near72 s df dm sm eq du x ey eu uy fu nh (h8 x)

end ProximityPrize.SubmissionBinaryLower.T60.Z5
end EarlierProof
