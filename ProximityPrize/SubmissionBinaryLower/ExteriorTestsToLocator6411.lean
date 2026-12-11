import ProximityPrize.SubmissionBinaryLower.ExteriorDescent6411
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402LocatorDivision
open B6402SeedCoordinates B6402PrimarySystem P64LineOrder
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {K L : Type} [Field K] [Field L] [CharP K 2] [CharP L 2]

theorem exterior_shift_seed6411 (e : K→+*L) (p : Polynomial (Polynomial K))
    (x : L) (n l : ℕ) :
    (((taylor (Polynomial.C x) (p.map (Polynomial.mapRingHom e))).coeff n).coeff l) =
      (taylor x (((Polynomial.Bivariate.swap p).coeff l).map e)).coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add,map_add,coeff_add,hp,hq]
  | monomial j a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add,Polynomial.map_add,coeff_add,ha,hb]
    | monomial i c =>
      simp only [Polynomial.map_monomial,
        Polynomial.Bivariate.swap_monomial_monomial,coeff_monomial,Finsupp.single_apply,
        taylor_coeff,hasseDeriv_monomial,eval_monomial]
      by_cases h : i=l
      · subst l
        simp only [ite_true,←C_pow,coeff_mul_C,nsmul_eq_mul,coeff_C_mul,coeff_monomial,Finsupp.single_apply]
        simp only [coe_mapRingHom,map_monomial,hasseDeriv_monomial,eval_monomial,←C_eq_natCast,coeff_C_mul,coeff_monomial,Finsupp.single_eq_same]
      · simp only [h,Ne.symm h,ite_false,←C_pow,coeff_mul_C,nsmul_eq_mul,coeff_C_mul,coeff_monomial,Finsupp.single_apply]
        simp only [coe_mapRingHom,map_monomial,←C_eq_natCast,coeff_C_mul,coeff_monomial,Finsupp.single_apply,h,ite_false,mul_zero,zero_mul,Polynomial.map_zero,map_zero,eval_zero]

theorem exterior_shift_coord6411 (e : K→+*L) (Q : BiPoly (Polynomial K))
    (x : L) (j n l : ℕ) :
    ((((lineShiftHom x 0 (liftExterior6411 e Q)).coeff j).coeff n).coeff l) =
      (taylor x (((Polynomial.Bivariate.swap (Q.coeff j)).coeff l).map e)).coeff n := by
  simpa [lineShiftHom,liftExterior6411,taylor_apply,coeff_map] using
    exterior_shift_seed6411 e (Q.coeff j) x n l

private theorem exterior_swap_coeff6411 {R : Type*} [CommRing R] (P : Polynomial R[X]) (a b : ℕ) :
    ((Polynomial.Bivariate.swap P).coeff a).coeff b=(P.coeff b).coeff a := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,coeff_add,hp,hq]
  | monomial j p =>
    induction p using Polynomial.induction_on' with
    | add u v hu hv => simp only [map_add,coeff_add,hu,hv]
    | monomial i c =>
      rw [Polynomial.Bivariate.swap_monomial_monomial]
      simp only [coeff_monomial,Finsupp.single_apply]
      by_cases a=i <;> by_cases b=j <;> simp [*,eq_comm]

theorem exteriorTests_low6411 {w W s q T H : ℕ}
    (e : K→+*L) (F : ContactPoly (Polynomial K)) (rho : K[X]) (hr : rho.Monic)
    (b J : ℕ) (u : Global K w W s q T) (hw : 0<w) (height : B6402MixedDegree.mixed q F≤H)
    (hu : exteriorTests6411 F rho b J (T+s*H) u=0) {x : L} (hx : (rho.map e).eval x=0)
    {h j : ℕ} (hh : h<b) (hj : j≤J+3*s+8*h) :
    ((lineShiftHom x 0 (liftExterior6411 e (resultant F (source q T u) 1 s))).coeff j).coeff (2*h)=0 := by
  ext l
  rw [coeff_zero,exterior_shift_coord6411]
  by_cases good : l≤T+s*H
  · exact exteriorTests_root6411 e F rho hr b J (T+s*H) u hu hh hj good hx
  · have hz : (Polynomial.Bivariate.swap ((resultant F (source q T u) 1 s).coeff j)).coeff l=0 := by
      ext a
      rw [coeff_zero,exterior_swap_coeff6411]
      by_contra ne
      have z := B6402RegularSystem.resultant_weight F (source q T u) q H T s height
        (source_bounds hw u).2.2.2 a j l ne
      simp only [zero_mul,zero_add,one_mul] at z
      omega
    rw [hz,Polynomial.map_zero,map_zero,coeff_zero]

#print axioms exteriorTests_low6411
end ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear
