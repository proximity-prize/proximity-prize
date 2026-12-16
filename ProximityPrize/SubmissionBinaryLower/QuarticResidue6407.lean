import ProximityPrize.SubmissionBinaryLower.SeedResidue6407
import ProximityPrize.SubmissionBinaryLower.B6401ResLineOrd
import ProximityPrize.SubmissionBinaryLower.B6401SmallAlg
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407QuarticResidue
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6407SeedResidue P64LineOrder
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K : Type*} [Field K] [CharP K 2]
local notation (priority := high) "X" => Polynomial.X

noncomputable def quadratic (b c : Polynomial K[X]) : BiPoly (Polynomial K) := C c+C b*X^2
noncomputable def quartic (a b c : Polynomial K[X]) : BiPoly (Polynomial K) := quadratic b c+C a*X^4

private theorem sq_add {R : Type*} [CommRing R] [CharP R 2] (x y : R) :
    (x+y)^2=x^2+y^2 := by
  have z : (2:R)=0 := CharTwo.two_eq_zero
  rw [add_sq,z,zero_mul,zero_mul,add_zero]

private theorem fourth_add {R : Type*} [CommRing R] [CharP R 2] (x y : R) :
    (x+y)^4=x^4+y^4 := by
  rw [show (x+y)^4=((x+y)^2)^2 by ring,sq_add,sq_add]
  ring

theorem slope_even (F : ContactPoly (Polynomial K)) (inv : contactDeriv F=0) (slope : F.natDegree≤1) :
    (F.coeff 1).derivative=0 := by
  have hc := congrArg (fun Q : ContactPoly (Polynomial K) => Q.coeff 2) inv
  rw [coeff_contactDeriv,coeff_zero,coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree<2)] at hc
  have hd : B6401ContactKerD.dXBi (0 : BiPoly (Polynomial K))=0 := by
    apply Polynomial.ext
    intro j
    simp [B6401ContactKerD.coeff_dXBi]
  rw [hd,zero_add] at hc
  simpa only [show (2:ℕ)≠0 by decide,↓reduceIte,show (2:ℕ)-1=1 by decide] using hc

theorem even_quartic (H : BiPoly (Polynomial K)) (hd : H.derivative=0) (degree : H.natDegree≤4) :
    H=quartic (H.coeff 4) (H.coeff 2) (H.coeff 0) := by
  have odd : ∀ j,j%2=1 → H.coeff j=0 := B6401SmallAlg.deriv_eq_zero_iff_even_coeffs H |>.mp hd
  apply Polynomial.ext
  intro j
  by_cases hj : j≤4
  · interval_cases j <;> simp [quartic,quadratic,coeff_C_mul_X_pow,odd]
  · have h0 : H.coeff j=0 := coeff_eq_zero_of_natDegree_lt (degree.trans_lt (by omega))
    have h1 : j≠0 := by omega
    have h2 : j≠2 := by omega
    have h4 : j≠4 := by omega
    simp [h0,quartic,quadratic,h2,h4,coeff_C_of_ne_zero h1]

noncomputable def translateX (x : K) (p : Polynomial K[X]) := p.comp (X+C (C x))

theorem shift_quartic (x : K) (y : K[X]) (a b c : Polynomial K[X]) :
    lineShiftHom x y (quartic a b c)=quartic (translateX x a) (translateX x b)
      (translateX x c+C (y^2)*translateX x b+C (y^4)*translateX x a) := by
  unfold quartic quadratic
  simp only [map_add,map_mul,map_pow,lineShiftHom_C,lineShiftHom_X,sq_add,fourth_add]
  simp only [translateX,map_add,map_mul,map_pow]
  ring

@[simp] theorem quartic_zero (a b c : Polynomial K[X]) : (quartic a b c).coeff 0=c := by
  simp [quartic,quadratic]
@[simp] theorem quartic_two (a b c : Polynomial K[X]) : (quartic a b c).coeff 2=b := by
  simp [quartic,quadratic]
@[simp] theorem quartic_four (a b c : Polynomial K[X]) : (quartic a b c).coeff 4=a := by
  simp [quartic,quadratic]

theorem shift_quadratic (x : K) (y : K[X]) (b c : Polynomial K[X]) :
    lineShiftHom x y (quadratic b c)=quadratic (translateX x b)
      (translateX x c+C (y^2)*translateX x b) := by
  simpa [quartic,translateX] using shift_quartic x y 0 b c

noncomputable def minorCoeff (m r s : ℕ) (a c : Polynomial K[X]) : Polynomial K[X] :=
  spatial m r a*spatial m s c-spatial m s a*spatial m r c

noncomputable def minor (m r s : ℕ) (H : BiPoly (Polynomial K)) : BiPoly (Polynomial K) :=
  quadratic (minorCoeff m r s (H.coeff 4) (H.coeff 2)) (minorCoeff m r s (H.coeff 4) (H.coeff 0))

private theorem sparse_C (m : ℕ) (x : K) : Sparse m (C x) := by
  intro j hj
  have hn : j≠0 := by intro h; exact hj (by rw [h,Nat.zero_mod])
  exact coeff_C_ne_zero hn

theorem sparse_line_square (q : ℕ) (u v : K) :
    Sparse (2*q) ((C u+X^q*C v)^2) := by
  rw [sq_add,mul_pow,←pow_mul,show q*2=2*q by omega,←map_pow,←map_pow]
  rw [mul_comm (X^(2*q)), C_mul_X_pow_eq_monomial]
  intro j hj
  have ne : 2*q≠j := by intro e; exact hj (by rw [←e,Nat.mod_self])
  rw [coeff_add,sparse_C _ _ _ hj,coeff_monomial]
  simp [Finsupp.single_apply,ne,Ne.symm ne]

private theorem translate_minorCoeff (m r s : ℕ) (x : K) (a b : Polynomial K[X]) :
    translateX x (minorCoeff m r s a b)=minorCoeff m r s (translateX x a) (translateX x b) := by
  unfold minorCoeff translateX
  rw [sub_comp,mul_comp,mul_comp]
  simp only [spatial_translate]

private theorem cross_coefficient {R : Type*} [CommRing R] (ar at' br bt cr ct d e : R) :
    (ar*ct-at'*cr)+d*(ar*bt-at'*br)=
      ar*(ct+d*bt+e*at')-at'*(cr+d*br+e*ar) := by ring

theorem shift_minor (m r s : ℕ) (x : K) (y : K[X])
    (hy : Sparse m (y^2)) (a b c : Polynomial K[X]) :
    lineShiftHom x y (minor m r s (quartic a b c)) =
      quadratic (minorCoeff m r s (translateX x a) (translateX x b))
        (minorCoeff m r s (translateX x a)
          (translateX x c+C (y^2)*translateX x b+C (y^4)*translateX x a)) := by
  have h4 : Sparse m (y^4) := by
    rw [show y^4=y^2*y^2 by ring]
    exact sparse_mul m hy hy
  rw [minor,quartic_zero,quartic_two,quartic_four,shift_quadratic,
    translate_minorCoeff,translate_minorCoeff]
  apply congrArg (quadratic _)
  unfold minorCoeff
  simp only [spatial_add,spatial_C_mul _ _ hy,spatial_C_mul _ _ h4]
  exact cross_coefficient _ _ _ _ _ _ _ _

end ProximityPrize.SubmissionBinaryLower.B6407QuarticResidue
